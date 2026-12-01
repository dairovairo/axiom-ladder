#!/usr/bin/env python3
"""Herramienta de Axiom Ladder (solo biblioteca estándar).

Uso:
  python tools/escalera.py validar              comprueba todos los datos y máquinas
  python tools/escalera.py escalera             imprime la escalera y las cotas de N_T
  python tools/escalera.py tareas [--json]      lista tareas abiertas para agentes
  python tools/escalera.py maquina RUTA [--pasos N]
                                                valida una máquina, busca ciclos y la simula
  python tools/escalera.py web DIR              genera la web estática en DIR

N_T = menor número de estados de una máquina de Turing (1 cinta, alfabeto {0,1},
cinta inicial en blanco) que no se detiene y cuya no-detención T no puede demostrar.
Si T es Σ₁-correcta, N_T es monótono: si A demuestra todo teorema Π₁ de B, N_B ≤ N_A.

Confianza: un registro con "verificada": false entró de forma automática y no está
verificado. Se muestra, se conserva y se puede mejorar, pero nunca cuenta para la cota
oficial ni propaga cotas por herencia.
"""
import json, os, re, sys, shutil
from collections import defaultdict

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(RAIZ, "data")
COLECCIONES = ("sistemas", "relaciones", "retos", "cotas", "evidencias", "enunciados", "decisiones")

TIPOS = {
    # tipo: (escalón estricto, hereda cotas de N_T de A a B, mismo peldaño)
    "con":  (1, True,  False),   # A ⊢ Con(B)
    "ext":  (0, True,  False),   # A extiende B: todo teorema de B es teorema de A
    "cons": (0, True,  True),    # A extiende B y es Π₁-conservativa: mismos teoremas Π₁
    "equi": (0, False, True),    # Con(A) ↔ Con(B)
    "rel":  (0, False, False),   # Con(A) → Con(B)
    "ord":  (1, False, False),   # ordinal teórico-demostrativo de A mayor que el de B
}
FORMULA = {"con": "{a} ⊢ Con({b})", "ext": "{a} ⊇ {b}", "cons": "{a} ≡Π₁ {b}",
           "equi": "{a} ≡ {b}", "rel": "Con({a}) → Con({b})", "ord": "|{a}| > |{b}|"}
ESTADOS_REL = {"afirmada": 0, "referencia": 1, "formalizada": 2, "revisada": 3}
ESTADOS_COTA = {"importada", "propuesta", "revisada"}
VEREDICTOS = {"demuestra", "refuta", "independiente"}
CERTIFICADOS = {"lean", "rocq", "isabelle", "metamath", "papel", "otro"}
TIPOS_EVIDENCIA = {"referencia": 1, "formal": 2, "refutacion": None, "solucion": None, "parcial": None}
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")
MAQ_RE = re.compile(r"^maquinas/[a-z0-9][a-z0-9-]*\.csv$")
PASOS_PARADA = 200_000
PASOS_CICLO = 50_000


def fiable(x):
    return x.get("verificada") is not False


def cargar(col):
    d = os.path.join(DATA, col)
    out, errores = {}, []
    if not os.path.isdir(d):
        return out, errores
    for f in sorted(os.listdir(d)):
        if not f.endswith(".json"):
            continue
        ruta = os.path.join(d, f)
        try:
            with open(ruta, encoding="utf-8") as fh:
                x = json.load(fh)
        except Exception as e:  # noqa: BLE001
            errores.append(f"{col}/{f}: JSON inválido ({e})")
            continue
        if not isinstance(x, dict):
            errores.append(f"{col}/{f}: debe ser un objeto JSON")
            continue
        if x.get("id") != f[:-5]:
            errores.append(f"{col}/{f}: el campo id debe ser '{f[:-5]}'")
        out[f[:-5]] = x
    return out, errores


def cargar_todo():
    datos, errores = {}, []
    for col in COLECCIONES:
        datos[col], e = cargar(col)
        errores += e
    datos["lean"] = cargar_lean()
    return datos, errores


def cargar_lean():
    """Resultados de tools/lean_verificar.py (los genera la integración continua; no se suben)."""
    out = {"enunciados": [], "pruebas": {}, "cotas": {}, "enunciados_cotas": [], "decisiones": {}, "enunciados_decisiones": []}
    ruta_dec = os.path.join(RAIZ, "lean", "Escalera", "Decisiones.lean")
    if os.path.isfile(ruta_dec):
        with open(ruta_dec, encoding="utf-8") as fh:
            out["enunciados_decisiones"] = sorted(x.replace("_", "-") for x in re.findall(r"^def\s+dec_([a-z0-9_]+)\s*:\s*Prop", fh.read(), re.M))
    ruta_enun = os.path.join(RAIZ, "lean", "Escalera", "Enunciados.lean")
    if os.path.isfile(ruta_enun):
        with open(ruta_enun, encoding="utf-8") as fh:
            out["enunciados"] = sorted(x.replace("_", "-") for x in re.findall(r"^def\s+(r_[a-z0-9_]+)\s*:\s*Prop", fh.read(), re.M))
    for ruta_cotas in (os.path.join(RAIZ, "lean", "Escalera", "Cotas.lean"),
                       os.path.join(RAIZ, "lean-zf", "EscaleraZF", "Cotas.lean"),
                       os.path.join(RAIZ, "lean-i3", "EscaleraI3", "Cotas.lean")):
        if os.path.isfile(ruta_cotas):
            with open(ruta_cotas, encoding="utf-8") as fh:
                out["enunciados_cotas"] += [x.replace("_", "-") for x in
                                            re.findall(r"^def\s+cota_([a-z0-9_]+)\s*:\s*Prop", fh.read(), re.M)]
    out["enunciados_cotas"].sort()
    for ruta in (os.environ.get("ESCALERA_LEAN", os.path.join(RAIZ, "lean-resultados.json")),
                 os.environ.get("ESCALERA_LEAN_ZF", os.path.join(RAIZ, "lean-zf-resultados.json")),
                 os.environ.get("ESCALERA_LEAN_I3", os.path.join(RAIZ, "lean-i3-resultados.json"))):
        if os.path.isfile(ruta):
            with open(ruta, encoding="utf-8") as fh:
                j = json.load(fh)
            for clave in ("pruebas", "cotas", "decisiones"):
                for k, v in j.get(clave, {}).items():
                    out[clave].setdefault(k, []).extend(v)
    return out


def cotas_lean_ok(datos):
    return {cid for cid, ps in (datos.get("lean") or {}).get("cotas", {}).items() if any(p.get("ok") for p in ps)}


def lean_ok(datos):
    return {rel for rel, ps in (datos.get("lean") or {}).get("pruebas", {}).items() if any(p.get("ok") for p in ps)}


# ---------------------------------------------------------------- máquinas
def leer_maquina(ruta):
    """Formato CSV: estado,lee,escribe,mueve,siguiente  (mueve L/R; siguiente = estado o H).
    El estado inicial es el de la primera línea de transición."""
    tabla, errores, inicial = {}, [], None
    with open(ruta, encoding="utf-8") as fh:
        for n, linea in enumerate(fh, 1):
            linea = linea.split("#", 1)[0].strip()
            if not linea or linea.lower().startswith("estado,"):
                continue
            p = [c.strip() for c in linea.split(",")]
            if len(p) != 5:
                errores.append(f"línea {n}: hacen falta 5 campos")
                continue
            q, lee, esc, mov, sig = p
            if not q or lee not in ("0", "1") or esc not in ("0", "1") or mov not in ("L", "R"):
                errores.append(f"línea {n}: lee/escribe deben ser 0 o 1 y mueve L o R")
                continue
            if inicial is None:
                inicial = q
            if (q, lee) in tabla:
                errores.append(f"línea {n}: transición repetida para ({q},{lee})")
            tabla[(q, lee)] = (esc, mov, sig)
    estados = {q for q, _ in tabla}
    for q in estados:
        for s in ("0", "1"):
            if (q, s) not in tabla:
                errores.append(f"al estado {q} le falta la transición al leer {s}")
    for (q, s), (_, _, sig) in tabla.items():
        if sig != "H" and sig not in estados:
            errores.append(f"({q},{s}) salta a un estado inexistente: {sig}")
    if "H" in estados:
        errores.append("H está reservado para la parada")
    if not tabla:
        errores.append("la máquina está vacía")
    return {"tabla": tabla, "inicial": inicial}, errores


def num_estados(m):
    return len({q for q, _ in m["tabla"]})


def forma_canonica(m):
    """Renombra los estados en orden de aparición desde el inicial: dos máquinas iguales
    salvo nombres de estados dan la misma cadena."""
    t, orden, cola = m["tabla"], {}, [m["inicial"]]
    while cola:
        q = cola.pop(0)
        if q in orden or q == "H":
            continue
        orden[q] = len(orden)
        for s in ("0", "1"):
            cola.append(t[(q, s)][2])
    for q in sorted({q for q, _ in t}):
        orden.setdefault(q, len(orden))
    nombre = lambda q: "H" if q == "H" else str(orden[q])  # noqa: E731
    filas = []
    for q in sorted(orden, key=orden.get):
        for s in ("0", "1"):
            e, mv, sig = t[(q, s)]
            filas.append(f"{e}{mv}{nombre(sig)}")
    return "_".join(filas)


def simular(m, pasos):
    t, q = m["tabla"], m["inicial"]
    cinta, pos = defaultdict(lambda: "0"), 0
    for i in range(pasos):
        esc, mov, sig = t[(q, cinta[pos])]
        cinta[pos] = esc
        pos += 1 if mov == "R" else -1
        if sig == "H":
            return "parada", i + 1
        q = sig
    return "sigue", pasos


def ciclo_demostrable(m, pasos=PASOS_CICLO):
    """Busca una prueba elemental de que la máquina NO para.
    - ciclo: se repite la configuración completa (estado, cabeza y cinta).
    - ciclo trasladado: en dos récords de posición hacia el mismo lado, con el mismo estado,
      la cinta coincide (desplazada) en toda la zona que la máquina visitó entre ambos.
      Entonces la máquina repite ese tramo para siempre, cada vez más lejos.
    Si existe, la no-detención se demuestra en aritmética débil, así que la máquina no
    puede dar una cota de independencia para ninguna teoría que contenga IΣ₁."""
    t, q = m["tabla"], m["inicial"]
    cinta, pos, lo, hi = {}, 0, 0, 0
    vistos = {}
    recs = {"R": [], "L": []}  # [paso, pos, estado, copia de la cinta, extremo opuesto visitado desde entonces]
    for paso in range(pasos):
        if paso < 20_000:
            clave = (q, pos, frozenset(k for k, v in cinta.items() if v == "1"))
            if clave in vistos:
                return f"ciclo: la configuración del paso {vistos[clave]} se repite en el paso {paso}"
            vistos[clave] = paso
        lado = "R" if pos > hi else "L" if pos < lo else None
        hi, lo = max(hi, pos), min(lo, pos)
        if lado:
            for p0, x0, q0, c0, ext0 in recs[lado][-200:]:
                if q0 != q:
                    continue
                dx = pos - x0
                rango = range(ext0, x0 + 1) if lado == "R" else range(x0, ext0 + 1)
                if all(cinta.get(k + dx, "0") == c0.get(k, "0") for k in rango):
                    return f"ciclo trasladado: el tramo del paso {p0} se repite desplazado en el paso {paso}"
            if len(cinta) <= 5000:
                recs[lado].append([paso, pos, q, dict(cinta), pos])
                if len(recs[lado]) > 200:
                    recs[lado].pop(0)
        # El extremo visitado desde cada récord es monótono a lo largo de la lista:
        # basta actualizar desde el más reciente hasta el primero que ya lo cumple.
        for r in reversed(recs["R"]):
            if r[4] <= pos:
                break
            r[4] = pos
        for r in reversed(recs["L"]):
            if r[4] >= pos:
                break
            r[4] = pos
        esc, mov, sig = t[(q, cinta.get(pos, "0"))]
        cinta[pos] = esc
        pos += 1 if mov == "R" else -1
        if sig == "H":
            return None
        q = sig
    return None


def revisar_maquina(ruta):
    m, e = leer_maquina(ruta)
    if e:
        return m, e
    res, n = simular(m, PASOS_PARADA)
    if res == "parada":
        return m, [f"la máquina para en el paso {n}; una máquina que para no da cota"]
    c = ciclo_demostrable(m)
    if c:
        return m, [f"su no-detención se demuestra de forma elemental ({c}); no puede ser independiente"]
    return m, []


# ---------------------------------------------------------------- escalera
def estado_efectivo(r, evid):
    """Estado de una relación contando las evidencias añadidas después."""
    nivel, fuente = ESTADOS_REL.get(r.get("estado"), 0), "propio"
    for e in evid:
        v = TIPOS_EVIDENCIA.get(e.get("tipo"))
        if v and v > nivel:
            nivel, fuente = v, e["id"]
    nombre = [k for k, v in ESTADOS_REL.items() if v == nivel][0]
    return nombre, fuente


def calcular(datos):
    sis, rels = datos["sistemas"], datos["relaciones"]
    evid = defaultdict(list)
    for e in datos.get("evidencias", {}).values():
        evid[e.get("objetivo")].append(e)
    par = {s: s for s in sis}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    validas = [r for r in rels.values() if r.get("a") in sis and r.get("b") in sis
               and r.get("a") != r.get("b") and r.get("tipo") in TIPOS]
    refutadas = {r["id"] for r in validas if any(e.get("tipo") == "refutacion" for e in evid["relaciones/" + r["id"]])}
    activas = [r for r in validas if r["id"] not in refutadas]
    for r in activas:
        if TIPOS[r["tipo"]][2]:
            x, y = find(r["a"]), find(r["b"])
            if x != y:
                par[x] = y
    aristas = [(find(r["a"]), find(r["b"]), TIPOS[r["tipo"]][0], r) for r in activas if not TIPOS[r["tipo"]][2]]
    tocados = {find(r["a"]) for r in activas} | {find(r["b"]) for r in activas}
    nivel = {g: 0 for g in tocados}
    ciclo, cambio, it = [], True, 0
    while cambio:
        cambio, it = False, it + 1
        if it > len(tocados) + 2:
            ciclo = ["hay un ciclo de relaciones estrictas"]
            break
        for hi, lo, w, r in aristas:
            if hi == lo:
                if w:
                    ciclo.append(f"{r['id']}: relación estricta dentro de un mismo peldaño")
                continue
            if nivel[hi] < nivel[lo] + w:
                nivel[hi], cambio = nivel[lo] + w, True

    con_bajo = {hi for hi, lo, w, r in aristas if hi != lo}
    flotantes = set()
    for g in tocados:
        if g in con_bajo or nivel[g] != 0:
            continue
        ups = [nivel[hi] for hi, lo, w, r in aristas if lo == g and hi != g]
        if ups and min(ups) > 1:
            flotantes.add(g)

    # Cotas oficiales: solo registros fiables; herencia solo por relaciones fiables con fuente.
    directa, candidatas = {}, defaultdict(list)
    cotas_ok = cotas_lean_ok(datos)
    for c in datos["cotas"].values():
        s, n = c.get("sistema"), c.get("estados")
        if s not in sis or not isinstance(n, int):
            continue
        candidatas[s].append(c)
        if (fiable(c) or c["id"] in cotas_ok) and (s not in directa or n < directa[s][0]):
            directa[s] = (n, c["id"])
    for s in candidatas:
        candidatas[s].sort(key=lambda c: (c["estados"], c["id"]))
    cota = {s: (v[0], v[1], None) for s, v in directa.items()}
    verificadas_lean = lean_ok(datos)
    seguras = [r for r in activas if r["id"] in verificadas_lean or (fiable(r) and ESTADOS_REL.get(r.get("estado"), 0) >= 1)]
    hereda = [(r["a"], r["b"], r) for r in seguras if TIPOS[r["tipo"]][1]]
    hereda += [(r["b"], r["a"], r) for r in seguras if r["tipo"] == "cons"]
    cambio = True
    while cambio:
        cambio = False
        for a, b, r in hereda:  # N_b ≤ N_a
            if a in cota and (b not in cota or cota[a][0] < cota[b][0]):
                cota[b] = (cota[a][0], cota[a][1], r["id"])
                cambio = True
    return {"find": find, "nivel": nivel, "tocados": tocados, "ciclo": ciclo, "cota": cota,
            "flotantes": flotantes, "directa": directa, "validas": validas, "candidatas": candidatas,
            "evid": evid, "refutadas": refutadas, "lean_ok": verificadas_lean, "cotas_lean_ok": cotas_ok}


# ---------------------------------------------------------------- decisiones
def contenciones(datos, calc):
    """Ternas (mayor, menor, solo_pi1): todo teorema de `menor` es teorema de `mayor`; con
    solo_pi1 = True, solo para enunciados Π₁ (la dirección inversa de una relación `cons`)."""
    out = []
    for r in calc["validas"]:
        if r["id"] in calc["refutadas"] or r["tipo"] not in ("ext", "cons"):
            continue
        if not (r["id"] in calc["lean_ok"] or (fiable(r) and ESTADOS_REL.get(r.get("estado"), 0) >= 1)):
            continue
        out.append((r["a"], r["b"], False))
        if r["tipo"] == "cons":
            out.append((r["b"], r["a"], True))
    return out


def decisiones_ok(datos):
    return {d for d, ps in (datos.get("lean") or {}).get("decisiones", {}).items() if any(p.get("ok") for p in ps)}


def calcular_decisiones(datos, calc):
    """Veredictos registrados más los que se deducen: lo que demuestra una teoría lo demuestra
    cualquiera que la contenga, y si una teoría no decide algo, tampoco lo decide ninguna contenida
    en ella. Devuelve ({(sistema, enunciado): info}, conflictos)."""
    ok = decisiones_ok(datos)
    tabla, conflictos = {}, []
    for d in sorted(datos["decisiones"].values(), key=lambda d: d["id"]):
        k = (d.get("sistema"), d.get("enunciado"))
        info = {"veredicto": d.get("veredicto"), "origen": d["id"], "derivada": False,
                "verificada_lean": d["id"] in ok, "fiable": fiable(d) or d["id"] in ok, "estado": d.get("estado")}
        if k in tabla and tabla[k]["veredicto"] != info["veredicto"]:
            conflictos.append(f"decisiones/{d['id']}: contradice a {tabla[k]['origen']} sobre {k[1]} en {k[0]}")
            continue
        if k not in tabla or (info["fiable"] and not tabla[k]["fiable"]):
            tabla[k] = info
    pares = contenciones(datos, calc)
    cambio = True
    while cambio:
        cambio = False
        for (s, e), info in list(tabla.items()):
            if not info["fiable"]:
                continue
            pi1 = datos["enunciados"].get(e, {}).get("clase") == "Π₁"
            for mayor, menor, solo_pi1 in pares:
                if solo_pi1 and not pi1:
                    continue
                if info["veredicto"] in ("demuestra", "refuta") and s == menor:
                    destino = mayor
                elif info["veredicto"] == "independiente" and s == mayor:
                    destino = menor
                else:
                    continue
                k = (destino, e)
                if k in tabla:
                    if tabla[k]["veredicto"] != info["veredicto"]:
                        msg = f"{e}: {destino} sale '{info['veredicto']}' (por {s}) y '{tabla[k]['veredicto']}' (por {tabla[k]['origen']})"
                        if msg not in conflictos:
                            conflictos.append(msg)
                    continue
                tabla[k] = {"veredicto": info["veredicto"], "origen": info["origen"], "derivada": True, "desde": s,
                            "verificada_lean": False, "fiable": True, "estado": info["estado"]}
                cambio = True
    return tabla, conflictos


# ---------------------------------------------------------------- validación
def es_https(u):
    return u is None or (isinstance(u, str) and re.match(r"^https://\S+$", u) is not None)


def validar(datos, errores):
    sis, rels, retos, cotas, evs = (datos[k] for k in COLECCIONES[:5])
    objetivos = {f"{col}/{k}" for col in ("sistemas", "relaciones", "retos", "cotas", "enunciados", "decisiones") for k in datos[col]}
    for col in COLECCIONES:
        for i, x in datos[col].items():
            if not ID_RE.match(i):
                errores.append(f"{col}/{i}: id solo con minúsculas, cifras y guiones (máx. 64)")
            if "verificada" in x and not isinstance(x["verificada"], bool):
                errores.append(f"{col}/{i}: 'verificada' debe ser true o false")
    for i, s in sis.items():
        for k in ("simbolo", "nombre", "axiomas"):
            if not isinstance(s.get(k), str) or not s[k].strip():
                errores.append(f"sistemas/{i}: falta '{k}'")
        if not isinstance(s.get("referencias", []), list):
            errores.append(f"sistemas/{i}: 'referencias' debe ser una lista")
        ax = s.get("axiomatizacion")
        if ax is not None:
            if not isinstance(ax, dict) or ax.get("finita") not in (True, False, None) or any(
                    ax.get(k) is not None and (not isinstance(ax.get(k), int) or ax.get(k) < 0) for k in ("esquemas", "axiomas")):
                errores.append(f"sistemas/{i}: 'axiomatizacion' debe ser {{finita: bool|null, esquemas: int, axiomas: int}}")
    for i, r in rels.items():
        if r.get("tipo") not in TIPOS:
            errores.append(f"relaciones/{i}: tipo debe ser uno de {sorted(TIPOS)}")
        for k in ("a", "b"):
            if r.get(k) not in sis:
                errores.append(f"relaciones/{i}: '{k}' = {r.get(k)!r} no es un sistema")
        if r.get("a") == r.get("b"):
            errores.append(f"relaciones/{i}: a y b deben ser distintos")
        if r.get("estado") not in ESTADOS_REL:
            errores.append(f"relaciones/{i}: estado debe ser uno de {sorted(ESTADOS_REL)}")
        if r.get("estado") in ("referencia", "formalizada", "revisada") and not (r.get("referencias") or r.get("enlace")):
            errores.append(f"relaciones/{i}: con estado '{r.get('estado')}' hace falta referencia o enlace")
        if r.get("estado") == "formalizada" and not r.get("enlace"):
            errores.append(f"relaciones/{i}: 'formalizada' exige enlace a la prueba formal")
        if not es_https(r.get("enlace")):
            errores.append(f"relaciones/{i}: enlace debe empezar por https://")
    for i, c in retos.items():
        for k in ("titulo", "enunciado"):
            if not isinstance(c.get(k), str) or not c[k].strip():
                errores.append(f"retos/{i}: falta '{k}'")
        if c.get("estado") not in ("abierto", "resuelto"):
            errores.append(f"retos/{i}: estado debe ser abierto o resuelto")
        if not es_https(c.get("enlace")):
            errores.append(f"retos/{i}: enlace debe empezar por https://")
    for i, e in evs.items():
        if e.get("objetivo") not in objetivos:
            errores.append(f"evidencias/{i}: objetivo {e.get('objetivo')!r} no existe (p. ej. 'relaciones/r-zf-z')")
        if e.get("tipo") not in TIPOS_EVIDENCIA:
            errores.append(f"evidencias/{i}: tipo debe ser uno de {sorted(TIPOS_EVIDENCIA)}")
        if not isinstance(e.get("resumen"), str) or not e["resumen"].strip():
            errores.append(f"evidencias/{i}: falta 'resumen'")
        if not (e.get("cita") or e.get("enlace")):
            errores.append(f"evidencias/{i}: hace falta 'cita' o 'enlace'")
        if e.get("tipo") == "formal" and not e.get("enlace"):
            errores.append(f"evidencias/{i}: una evidencia formal exige enlace a la prueba")
        if not es_https(e.get("enlace")):
            errores.append(f"evidencias/{i}: enlace debe empezar por https://")
    for i, e in datos["enunciados"].items():
        for k in ("nombre", "resumen"):
            if not isinstance(e.get(k), str) or not e[k].strip():
                errores.append(f"enunciados/{i}: falta '{k}'")
        if e.get("lean") is not None and not (isinstance(e["lean"], str) and re.match(r"^[a-z0-9_]+$", e["lean"])):
            errores.append(f"enunciados/{i}: 'lean' debe ser el nombre de una definición de Escalera.Referencia o null")
    for i, d in datos["decisiones"].items():
        if d.get("sistema") not in sis:
            errores.append(f"decisiones/{i}: sistema {d.get('sistema')!r} no existe")
        if d.get("enunciado") not in datos["enunciados"]:
            errores.append(f"decisiones/{i}: enunciado {d.get('enunciado')!r} no existe")
        if d.get("veredicto") not in VEREDICTOS:
            errores.append(f"decisiones/{i}: veredicto debe ser uno de {sorted(VEREDICTOS)}")
        if d.get("estado") not in ("afirmada", "referencia", "formalizada"):
            errores.append(f"decisiones/{i}: estado debe ser afirmada, referencia o formalizada")
        if d.get("estado") != "afirmada" and not (d.get("referencias") or d.get("enlace")):
            errores.append(f"decisiones/{i}: con estado '{d.get('estado')}' hace falta referencia o enlace")
        if not es_https(d.get("enlace")):
            errores.append(f"decisiones/{i}: enlace debe empezar por https://")
    for i, c in cotas.items():
        if c.get("sistema") not in sis:
            errores.append(f"cotas/{i}: sistema {c.get('sistema')!r} no existe")
        n = c.get("estados")
        if not isinstance(n, int) or isinstance(n, bool) or n < 1:
            errores.append(f"cotas/{i}: 'estados' debe ser un entero positivo")
        if c.get("estado") not in ESTADOS_COTA:
            errores.append(f"cotas/{i}: estado debe ser uno de {sorted(ESTADOS_COTA)}")
        cert = c.get("certificado")
        if not isinstance(cert, dict) or cert.get("tipo") not in CERTIFICADOS:
            errores.append(f"cotas/{i}: certificado.tipo debe ser uno de {sorted(CERTIFICADOS)}")
        elif not cert.get("enlace") or not es_https(cert.get("enlace")):
            errores.append(f"cotas/{i}: certificado.enlace (https) es obligatorio")
        if not c.get("maquina") and not c.get("maquina_externa"):
            errores.append(f"cotas/{i}: hace falta 'maquina' (archivo en maquinas/) o 'maquina_externa'")
        if not es_https(c.get("maquina_externa")):
            errores.append(f"cotas/{i}: maquina_externa debe empezar por https://")
        if c.get("maquina"):
            ruta = os.path.join(RAIZ, str(c["maquina"]))
            if not isinstance(c["maquina"], str) or not MAQ_RE.match(c["maquina"]) or not os.path.isfile(ruta):
                errores.append(f"cotas/{i}: no existe {c['maquina']} dentro de maquinas/")
            else:
                m, e = revisar_maquina(ruta)
                errores += [f"{c['maquina']}: {x}" for x in e]
                if not e and num_estados(m) != n:
                    errores.append(f"cotas/{i}: la máquina tiene {num_estados(m)} estados, no {n}")
    for f in sorted(os.listdir(os.path.join(RAIZ, "maquinas"))):
        if f.endswith(".csv"):
            _, e = leer_maquina(os.path.join(RAIZ, "maquinas", f))
            errores += [f"maquinas/{f}: {x}" for x in e]
    calc = calcular(datos)
    errores += calc["ciclo"]
    errores += [f"decisiones incoherentes: {c}" for c in calcular_decisiones(datos, calc)[1]]
    return errores


# ---------------------------------------------------------------- desempate
def economia(s):
    """Clave de desempate entre sistemas de la misma fuerza: menor es más económico.
    1) finitamente axiomatizable antes que no (desconocido al final);
    2) menos esquemas en la presentación estándar; 3) menos axiomas sueltos."""
    a = s.get("axiomatizacion") or {}
    fin = {True: 0, False: 1}.get(a.get("finita"), 2)
    return (fin, a.get("esquemas", 99) if a.get("esquemas") is not None else 99,
            a.get("axiomas", 999) if a.get("axiomas") is not None else 999, s.get("simbolo", ""))


# ---------------------------------------------------------------- salidas
def peldaños(datos, calc):
    sis = datos["sistemas"]
    grupos = defaultdict(list)
    for s in sis:
        grupos[calc["find"](s)].append(s)
    colocados = [g for g in calc["tocados"] if g in grupos and g not in calc["flotantes"]]
    top = max([calc["nivel"][g] for g in colocados] or [0])
    filas = []
    for k in range(top, -1, -1):
        gs = sorted([g for g in colocados if calc["nivel"][g] == k])
        if gs:
            filas.append((k, [sorted(grupos[g], key=lambda i: economia(sis[i])) for g in gs]))
    sueltos = sorted(s for s in sis if calc["find"](s) not in calc["tocados"])
    flot = sorted(sorted(grupos[g], key=lambda i: economia(sis[i])) for g in calc["flotantes"] if g in grupos)
    return filas, sueltos, flot


def tareas(datos, calc):
    t = []
    sis = datos["sistemas"]
    for s in sorted(sis):
        c, cand = calc["cota"].get(s), calc["candidatas"].get(s, [])
        sim = sis[s]["simbolo"]
        alt = (f" Hay {len(cand)} máquina(s) registrada(s) para este sistema: puedes partir de ellas o empezar de cero."
               if cand else " Todavía no hay ninguna máquina: empiezas de cero.")
        if c:
            tipo = "bajar-cota" if s in calc["directa"] else "primera-cota"
            tit = (f"Bajar la cota de N_T para {sim} (oficial ≤ {c[0]})" if not c[2] else
                   f"Primera máquina propia para {sim} (oficial ≤ {c[0]}, heredada)")
        else:
            tipo, tit = "primera-cota", f"Primera cota de N_T para {sim}"
        t.append({"id": f"cota-{s}", "tipo": tipo, "sistema": s, "titulo": tit,
                  "detalle": "Construye una máquina cuya no-detención el sistema no pueda demostrar, con certificado "
                             "formal, o importa una cota publicada." + alt})
        for x in cand:
            if x["id"] in calc["cotas_lean_ok"]:
                continue
            if x["id"] in (datos.get("lean") or {}).get("enunciados_cotas", []):
                t.insert(0, {"id": f"lean-{x['id']}", "tipo": "lean", "sistema": s,
                             "titulo": f"Demostrar en Lean la cota {x['estados']} de {sim}",
                             "detalle": f"Hay enunciado oficial (Escalera.Cotas.cota_{x['id'].replace('-', '_')}). "
                                        "Una prueba que compile la convierte en cota oficial sin intervención humana."})
            elif not fiable(x):
                t.append({"id": f"verificar-{x['id']}", "tipo": "verificar", "sistema": s,
                          "titulo": f"Verificar la cota {x['estados']} de {sim} (entró sin verificar)",
                          "detalle": "Revisa el certificado enlazado. Si es correcto, añade una evidencia formal; "
                                     "si no, una refutación con el fallo concreto."})
    for r in sorted(datos["relaciones"].values(), key=lambda r: r["id"]):
        if r["id"] in calc["refutadas"]:
            continue
        f = FORMULA.get(r.get("tipo"), "?").format(a=sis.get(r.get("a"), {}).get("simbolo", r.get("a")),
                                                    b=sis.get(r.get("b"), {}).get("simbolo", r.get("b")))
        est, _ = estado_efectivo(r, calc["evid"]["relaciones/" + r["id"]])
        if est == "afirmada":
            t.append({"id": f"ref-{r['id']}", "tipo": "referencia", "titulo": f"Encontrar referencia exacta: {f}",
                      "detalle": "Añade una evidencia con el teorema concreto (libro, artículo, número de resultado), "
                                 "o una refutación con su fuente."})
        elif est == "referencia":
            t.append({"id": f"formal-{r['id']}", "tipo": "formalizar", "titulo": f"Formalizar: {f}",
                      "detalle": "Formaliza la relación en Lean (u otro asistente) y añade una evidencia formal con el enlace."})
        if not fiable(r):
            t.append({"id": f"verificar-{r['id']}", "tipo": "verificar", "titulo": f"Comprobar una relación sin verificar: {f}",
                      "detalle": "Entró de forma automática. Confírmala con una evidencia o refútala con su fuente."})
    for rel in (datos.get("lean") or {}).get("enunciados", []):
        r = datos["relaciones"].get(rel)
        if r and rel not in calc["lean_ok"]:
            f = FORMULA.get(r.get("tipo"), "?").format(a=sis[r["a"]]["simbolo"], b=sis[r["b"]]["simbolo"])
            t.insert(0, {"id": f"lean-{rel}", "tipo": "lean", "titulo": f"Demostrar en Lean: {f}",
                         "detalle": f"Hay enunciado oficial (Escalera.Enunciados.{rel.replace('-', '_')}). Una prueba que "
                                    "compile se verifica sola y la relación pasa a verificada."})
    ok_dec = decisiones_ok(datos)
    for did in (datos.get("lean") or {}).get("enunciados_decisiones", []):
        d = datos["decisiones"].get(did)
        if d and did not in ok_dec:
            en = datos["enunciados"].get(d["enunciado"], {}).get("nombre", d["enunciado"])
            t.insert(0, {"id": f"lean-dec-{did}", "tipo": "lean", "sistema": d["sistema"],
                         "titulo": f"Demostrar en Lean: {sis[d['sistema']]['simbolo']} {d['veredicto']} «{en}»",
                         "detalle": f"Hay enunciado oficial (Escalera.Decisiones.dec_{did.replace('-', '_')}). Una prueba que compile "
                                    "lo deja verificado en la ficha de la teoría."})
    for e in sorted(datos["enunciados"].values(), key=lambda e: e["id"]):
        if not e.get("lean"):
            t.append({"id": f"enunciado-{e['id']}", "tipo": "formalizar", "titulo": f"Escribir en Lean el enunciado «{e['nombre']}»",
                      "detalle": "Propón una fórmula aritmética o conjuntista fiel en Lean como evidencia de tipo 'parcial' "
                                 f"sobre enunciados/{e['id']}. Hasta que exista, sus veredictos no se pueden verificar por ordenador."})
    for c in sorted(datos["retos"].values(), key=lambda c: c["id"]):
        if c.get("estado") == "abierto":
            t.append({"id": f"reto-{c['id']}", "tipo": "reto", "titulo": c["titulo"], "detalle": c["enunciado"]})
    for s in sorted(s for s in sis if not any(r.get("a") == s or r.get("b") == s for r in datos["relaciones"].values())):
        t.append({"id": f"situar-{s}", "tipo": "situar", "titulo": f"Situar {sis[s]['simbolo']} en la escalera",
                  "detalle": "Añade al menos una relación con referencia que lo conecte con otro sistema."})
    return t


def cmd_escalera(datos):
    calc = calcular(datos)
    filas, sueltos, flot = peldaños(datos, calc)
    sis = datos["sistemas"]

    def et(s):
        c, cand = calc["cota"].get(s), calc["candidatas"].get(s, [])
        txt = sis[s]["simbolo"] + (f" [N≤{c[0]}{'*' if c[2] else ''}]" if c else "")
        sinv = [x["estados"] for x in cand if not fiable(x)]
        if sinv and (not c or min(sinv) < c[0]):
            txt += f" (sin verificar ≤{min(sinv)})"
        return txt
    for k, grupos in filas:
        print(f"{k:>3} │ " + "   ".join(" ≡ ".join(et(s) for s in g) for g in grupos))
    if flot:
        print("solo con cota superior: " + "   ".join(" ≡ ".join(et(s) for s in g) for g in flot))
    if sueltos:
        print("sin situar: " + ", ".join(et(s) for s in sueltos))
    print("\n* cota heredada de un sistema más fuerte")
    for c in calc["ciclo"]:
        print("AVISO:", c)


def construir_web(datos, destino):
    calc = calcular(datos)
    tdec, _ = calcular_decisiones(datos, calc)
    filas, sueltos, flot = peldaños(datos, calc)
    sis = datos["sistemas"]
    rels = []
    for r in sorted(datos["relaciones"].values(), key=lambda r: r["id"]):
        est, _ = estado_efectivo(r, calc["evid"]["relaciones/" + r["id"]])
        if r["id"] in calc["lean_ok"]:
            est = "verificada en Lean"
        rels.append({**r, "estado_efectivo": est, "refutada": r["id"] in calc["refutadas"],
                     "lean": (datos.get("lean") or {}).get("pruebas", {}).get(r["id"], []),
                     "enunciado_lean": r["id"] in (datos.get("lean") or {}).get("enunciados", []),
                     "formula": FORMULA.get(r.get("tipo"), "?").format(a=sis[r["a"]]["simbolo"], b=sis[r["b"]]["simbolo"])})
    out = {
        "sistemas": [{**s, "cota": ({"estados": calc["cota"][i][0], "fuente": calc["cota"][i][1],
                                     "heredada_por": calc["cota"][i][2]} if i in calc["cota"] else None),
                      "candidatas": [c["id"] for c in calc["candidatas"].get(i, [])],
                      "nivel": calc["nivel"].get(calc["find"](i))} for i, s in sorted(sis.items())],
        "relaciones": rels,
        "retos": sorted(datos["retos"].values(), key=lambda c: (c["estado"] != "abierto", c["id"])),
        "cotas": [{**c, "verificada_lean": c["id"] in calc["cotas_lean_ok"],
                   "enunciado_lean": c["id"] in (datos.get("lean") or {}).get("enunciados_cotas", [])}
                  for c in sorted(datos["cotas"].values(), key=lambda c: (c["sistema"], c["estados"]))],
        "evidencias": sorted(datos["evidencias"].values(), key=lambda e: e["id"]),
        "enunciados": [{**e, "veredictos": [{"sistema": s_, **{k: v for k, v in info.items()}}
                                             for (s_, e_), info in sorted(tdec.items()) if e_ == e["id"]]}
                       for e in sorted(datos["enunciados"].values(), key=lambda e: e["id"])],
        "peldanos": [{"nivel": k, "grupos": g} for k, g in filas],
        "sueltos": sueltos,
        "flotantes": flot,
        "tareas": tareas(datos, calc),
        "avisos": calc["ciclo"],
    }
    os.makedirs(destino, exist_ok=True)
    with open(os.path.join(destino, "data.json"), "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False, separators=(",", ":"))
    shutil.copy(os.path.join(RAIZ, "site", "index.html"), os.path.join(destino, "index.html"))
    print(f"web generada en {destino} ({len(out['sistemas'])} sistemas, {len(out['tareas'])} tareas)")


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd = argv[1]
    if cmd == "maquina":
        if len(argv) < 3:
            print("uso: escalera.py maquina RUTA [--pasos N]")
            return 2
        pasos = int(argv[argv.index("--pasos") + 1]) if "--pasos" in argv else 10000
        m, e = leer_maquina(argv[2])
        for x in e:
            print("ERROR:", x)
        if e:
            return 1
        c = ciclo_demostrable(m)
        if c:
            print("AVISO: su no-detención se demuestra de forma elemental:", c)
        res, n = simular(m, pasos)
        print(f"{num_estados(m)} estados; tras {n} pasos: {res}")
        return 0
    datos, errores = cargar_todo()
    if cmd == "validar":
        errores = validar(datos, errores)
        for x in errores:
            print("ERROR:", x)
        print(f"{len(datos['sistemas'])} sistemas, {len(datos['relaciones'])} relaciones, {len(datos['cotas'])} cotas, "
              f"{len(datos['evidencias'])} evidencias, {len(datos['retos'])} retos: "
              + ("OK" if not errores else f"{len(errores)} errores"))
        return 1 if errores else 0
    if errores:
        for x in errores:
            print("ERROR:", x)
        return 1
    if cmd == "escalera":
        cmd_escalera(datos)
    elif cmd == "tareas":
        t = tareas(datos, calcular(datos))
        if "--json" in argv:
            print(json.dumps(t, ensure_ascii=False, indent=2))
        else:
            for x in t:
                print(f"[{x['tipo']}] {x['id']}: {x['titulo']}")
    elif cmd == "web":
        construir_web(datos, argv[2] if len(argv) > 2 else "_site")
    else:
        print(f"comando desconocido: {cmd}")
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
