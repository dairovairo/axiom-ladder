#!/usr/bin/env python3
"""Herramienta de la Escalera de axiomas (solo biblioteca estándar).

Uso:
  python tools/escalera.py validar              comprueba todos los datos y máquinas
  python tools/escalera.py escalera             imprime la escalera y las cotas de N_T
  python tools/escalera.py tareas [--json]      lista tareas abiertas para agentes
  python tools/escalera.py maquina RUTA [--pasos N]
                                                valida una máquina y la simula N pasos
  python tools/escalera.py web DIR              genera la web estática en DIR

N_T = menor número de estados de una máquina de Turing (1 cinta, alfabeto {0,1},
cinta inicial en blanco) que no se detiene y cuya no-detención T no puede demostrar.
Si T es Σ₁-correcta, N_T es monótono: si A demuestra todo teorema Π₁ de B, N_B ≤ N_A.
"""
import json, os, re, sys, shutil
from collections import defaultdict

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(RAIZ, "data")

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
ESTADOS_REL = {"afirmada", "referencia", "formalizada", "revisada"}
ESTADOS_COTA = {"importada", "propuesta", "revisada"}
CERTIFICADOS = {"lean", "rocq", "isabelle", "metamath", "papel", "otro"}
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,63}$")


def cargar(col):
    d = os.path.join(DATA, col)
    out, errores = {}, []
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
    for col in ("sistemas", "relaciones", "retos", "cotas"):
        datos[col], e = cargar(col)
        errores += e
    return datos, errores


# ---------------------------------------------------------------- máquinas
def leer_maquina(ruta):
    """Formato CSV: estado,lee,escribe,mueve,siguiente  (mueve L/R; siguiente = estado o H).
    Líneas vacías y comentarios con # se ignoran. Devuelve (tabla, errores)."""
    tabla, errores = {}, []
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
            if lee not in ("0", "1") or esc not in ("0", "1") or mov not in ("L", "R"):
                errores.append(f"línea {n}: lee/escribe deben ser 0 o 1 y mueve L o R")
                continue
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
    return tabla, errores


def num_estados(tabla):
    return len({q for q, _ in tabla})


def simular(tabla, pasos, inicial=None):
    if not tabla:
        return "vacía", 0
    q = inicial or sorted({k[0] for k in tabla}, key=lambda s: (len(s), s))[0]
    cinta, pos = defaultdict(lambda: "0"), 0
    for i in range(pasos):
        esc, mov, sig = tabla[(q, cinta[pos])]
        cinta[pos] = esc
        pos += 1 if mov == "R" else -1
        if sig == "H":
            return "parada", i + 1
        q = sig
    return "sigue", pasos


# ---------------------------------------------------------------- escalera
def calcular(datos):
    sis, rels = datos["sistemas"], datos["relaciones"]
    par = {s: s for s in sis}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    validas = [r for r in rels.values() if r.get("a") in sis and r.get("b") in sis
               and r.get("a") != r.get("b") and r.get("tipo") in TIPOS]
    for r in validas:
        if TIPOS[r["tipo"]][2]:
            x, y = find(r["a"]), find(r["b"])
            if x != y:
                par[x] = y
    aristas = [(find(r["a"]), find(r["b"]), TIPOS[r["tipo"]][0], r) for r in validas
               if not TIPOS[r["tipo"]][2]]
    tocados = {find(r["a"]) for r in validas} | {find(r["b"]) for r in validas}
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

    # Grupos que solo tienen cota superior (nada conocido por debajo) y cuelgan de algo alto.
    con_bajo = {hi for hi, lo, w, r in aristas if hi != lo}
    flotantes = set()
    for g in tocados:
        if g in con_bajo or nivel[g] != 0:
            continue
        ups = [nivel[hi] for hi, lo, w, r in aristas if lo == g and hi != g]
        if ups and min(ups) > 1:
            flotantes.add(g)

    # Cotas de N_T: certificadas (mínimo por sistema) y heredadas a lo largo de con/ext/cons.
    directa = {}
    for c in datos["cotas"].values():
        s, n = c.get("sistema"), c.get("estados")
        if s in sis and isinstance(n, int) and (s not in directa or n < directa[s][0]):
            directa[s] = (n, c["id"])
    cota = {s: (v[0], v[1], None) for s, v in directa.items()}
    # Solo heredan las relaciones con fuente: una afirmación sin referencia no propaga cotas.
    fiables = [r for r in validas if r.get("estado") in ("referencia", "formalizada", "revisada")]
    hereda = [(r["a"], r["b"], r) for r in fiables if TIPOS[r["tipo"]][1]]
    hereda += [(r["b"], r["a"], r) for r in fiables if r["tipo"] == "cons"]
    cambio = True
    while cambio:
        cambio = False
        for a, b, r in hereda:  # N_b ≤ N_a
            if a in cota and (b not in cota or cota[a][0] < cota[b][0]):
                cota[b] = (cota[a][0], cota[a][1], r["id"])
                cambio = True
    return {"find": find, "nivel": nivel, "tocados": tocados, "ciclo": ciclo, "cota": cota,
            "flotantes": flotantes,
            "directa": directa, "validas": validas}


# ---------------------------------------------------------------- validación
def es_https(u):
    return u is None or (isinstance(u, str) and re.match(r"^https://\S+$", u) is not None)


def validar(datos, errores):
    sis, rels, retos, cotas = (datos[k] for k in ("sistemas", "relaciones", "retos", "cotas"))
    for i, s in sis.items():
        if not ID_RE.match(i):
            errores.append(f"sistemas/{i}: id solo con minúsculas, cifras y guiones")
        for k in ("simbolo", "nombre", "axiomas"):
            if not isinstance(s.get(k), str) or not s[k].strip():
                errores.append(f"sistemas/{i}: falta '{k}'")
        if not isinstance(s.get("referencias", []), list):
            errores.append(f"sistemas/{i}: 'referencias' debe ser una lista")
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
    for i, c in cotas.items():
        if c.get("sistema") not in sis:
            errores.append(f"cotas/{i}: sistema {c.get('sistema')!r} no existe")
        if not isinstance(c.get("estados"), int) or c["estados"] < 1:
            errores.append(f"cotas/{i}: 'estados' debe ser un entero positivo")
        if c.get("estado") not in ESTADOS_COTA:
            errores.append(f"cotas/{i}: estado debe ser uno de {sorted(ESTADOS_COTA)}")
        cert = c.get("certificado") or {}
        if cert.get("tipo") not in CERTIFICADOS:
            errores.append(f"cotas/{i}: certificado.tipo debe ser uno de {sorted(CERTIFICADOS)}")
        if not cert.get("enlace") or not es_https(cert.get("enlace")):
            errores.append(f"cotas/{i}: certificado.enlace (https) es obligatorio")
        if not c.get("maquina") and not c.get("maquina_externa"):
            errores.append(f"cotas/{i}: hace falta 'maquina' (archivo en maquinas/) o 'maquina_externa'")
        if not es_https(c.get("maquina_externa")):
            errores.append(f"cotas/{i}: maquina_externa debe empezar por https://")
        if c.get("maquina"):
            ruta = os.path.join(RAIZ, c["maquina"])
            if not re.match(r"^maquinas/[a-z0-9][a-z0-9-]*\.csv$", c["maquina"]) or not os.path.isfile(ruta):
                errores.append(f"cotas/{i}: no existe {c['maquina']} dentro de maquinas/")
            else:
                tabla, e = leer_maquina(ruta)
                errores += [f"{c['maquina']}: {x}" for x in e]
                if not e and num_estados(tabla) != c.get("estados"):
                    errores.append(f"cotas/{i}: la máquina tiene {num_estados(tabla)} estados, no {c.get('estados')}")
                if not e:
                    res, _ = simular(tabla, 100000)
                    if res == "parada":
                        errores.append(f"cotas/{i}: la máquina se detiene; una máquina que para no da cota")
    for f in sorted(os.listdir(os.path.join(RAIZ, "maquinas"))):
        if f.endswith(".csv"):
            _, e = leer_maquina(os.path.join(RAIZ, "maquinas", f))
            errores += [f"maquinas/{f}: {x}" for x in e]
    calc = calcular(datos)
    errores += calc["ciclo"]
    return errores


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
            filas.append((k, [sorted(grupos[g]) for g in gs]))
    sueltos = sorted(s for s in sis if calc["find"](s) not in calc["tocados"])
    flot = sorted(sorted(grupos[g]) for g in calc["flotantes"] if g in grupos)
    return filas, sueltos, flot


def tareas(datos, calc):
    t = []
    sis = datos["sistemas"]
    for s in sorted(sis):
        c = calc["cota"].get(s)
        sim = sis[s]["simbolo"]
        if s in calc["directa"]:
            t.append({"id": f"cota-{s}", "tipo": "bajar-cota", "sistema": s,
                      "titulo": f"Bajar la cota de N_T para {sim} (ahora ≤ {c[0]})",
                      "detalle": "Construye una máquina con menos estados cuya no-detención no demuestre el sistema, con certificado formal."})
        elif c:
            t.append({"id": f"cota-{s}", "tipo": "primera-cota", "sistema": s,
                      "titulo": f"Primera cota propia de N_T para {sim} (heredada ≤ {c[0]})",
                      "detalle": "La cota actual se hereda de un sistema más fuerte. Una máquina específica para este sistema debería dar bastante menos."})
        else:
            t.append({"id": f"cota-{s}", "tipo": "primera-cota", "sistema": s,
                      "titulo": f"Primera cota de N_T para {sim}",
                      "detalle": "No hay ninguna cota. Vale también importar una cota publicada, con su certificado."})
    for r in sorted(datos["relaciones"].values(), key=lambda r: r["id"]):
        f = FORMULA.get(r.get("tipo"), "?").format(a=sis.get(r.get("a"), {}).get("simbolo", r.get("a")),
                                                    b=sis.get(r.get("b"), {}).get("simbolo", r.get("b")))
        if r.get("estado") == "afirmada":
            t.append({"id": f"ref-{r['id']}", "tipo": "referencia", "titulo": f"Encontrar referencia exacta: {f}",
                      "detalle": "Cita el teorema concreto (libro, artículo, número de resultado) o refuta la relación."})
        elif r.get("estado") == "referencia":
            t.append({"id": f"formal-{r['id']}", "tipo": "formalizar", "titulo": f"Formalizar: {f}",
                      "detalle": "Formaliza la relación en Lean (u otro asistente) y enlaza la prueba."})
    for c in sorted(datos["retos"].values(), key=lambda c: c["id"]):
        if c.get("estado") == "abierto":
            t.append({"id": f"reto-{c['id']}", "tipo": "reto", "titulo": c["titulo"], "detalle": c["enunciado"]})
    nuevos = [s for s in sis if not any(r.get("a") == s or r.get("b") == s for r in datos["relaciones"].values())]
    for s in sorted(nuevos):
        t.append({"id": f"situar-{s}", "tipo": "situar", "titulo": f"Situar {sis[s]['simbolo']} en la escalera",
                  "detalle": "Añade al menos una relación con referencia que lo conecte con otro sistema."})
    return t


def cmd_escalera(datos):
    calc = calcular(datos)
    filas, sueltos, flot = peldaños(datos, calc)
    sis = datos["sistemas"]

    def et(s):
        c = calc["cota"].get(s)
        return sis[s]["simbolo"] + (f" [N≤{c[0]}{'*' if c[2] else ''}]" if c else "")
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
    filas, sueltos, flot = peldaños(datos, calc)
    sis = datos["sistemas"]
    out = {
        "sistemas": [{**s, "cota": ({"estados": calc["cota"][i][0], "fuente": calc["cota"][i][1],
                                     "heredada_por": calc["cota"][i][2]} if i in calc["cota"] else None),
                      "nivel": calc["nivel"].get(calc["find"](i))} for i, s in sorted(sis.items())],
        "relaciones": [{**r, "formula": FORMULA.get(r.get("tipo"), "?").format(
            a=sis[r["a"]]["simbolo"], b=sis[r["b"]]["simbolo"])} for r in sorted(datos["relaciones"].values(), key=lambda r: r["id"])],
        "retos": sorted(datos["retos"].values(), key=lambda c: (c["estado"] != "abierto", c["id"])),
        "cotas": sorted(datos["cotas"].values(), key=lambda c: (c["sistema"], c["estados"])),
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
        tabla, e = leer_maquina(argv[2])
        for x in e:
            print("ERROR:", x)
        if e:
            return 1
        res, n = simular(tabla, pasos)
        print(f"{num_estados(tabla)} estados; tras {n} pasos: {res}")
        return 0
    datos, errores = cargar_todo()
    if cmd == "validar":
        errores = validar(datos, errores)
        for x in errores:
            print("ERROR:", x)
        print(f"{len(datos['sistemas'])} sistemas, {len(datos['relaciones'])} relaciones, "
              f"{len(datos['cotas'])} cotas, {len(datos['retos'])} retos: "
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
