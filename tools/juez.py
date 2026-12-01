#!/usr/bin/env python3
"""Juez automático de pull requests.

Se ejecuta SIEMPRE con el código de la rama principal (nunca con el del PR) y trata
los archivos del PR como datos. Decide una de tres cosas:

  fusionar  todo lo que cambia mejora el estado, es coherente y está verificado por máquina
  esperar   mejora y es coherente, pero algo no se puede verificar automáticamente
  cerrar    no mejora nada, es incoherente o toca lo que no debe

Uso:
  python tools/juez.py --base DIR_MAIN --pr DIR_PR --cambios cambios.txt [--salida veredicto.json]

cambios.txt es la salida de `git diff --name-status main...pr`.
"""
import argparse, importlib.util, json, os, re, shutil, sys, tempfile

PERMITIDAS = ("data/sistemas/", "data/relaciones/", "data/retos/", "data/cotas/", "data/evidencias/", "maquinas/",
              "data/enunciados/", "data/decisiones/",
              "lean/Escalera/Pruebas/", "lean-zf/EscaleraZF/Pruebas/", "lean-i3/EscaleraI3/Pruebas/")


def cargar_modulo(base):
    spec = importlib.util.spec_from_file_location("escalera", os.path.join(base, "tools", "escalera.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def datos_de(esc, raiz):
    esc.RAIZ, esc.DATA = raiz, os.path.join(raiz, "data")
    d, errores = esc.cargar_todo()
    return d, errores


def superponer(base, pr, rutas):
    """Resultado de fusionar: la rama principal actual más los archivos del PR."""
    res = tempfile.mkdtemp(prefix="juez-")
    for sub in ("data", "maquinas"):
        shutil.copytree(os.path.join(base, sub), os.path.join(res, sub))
    shutil.copytree(os.path.join(base, "lean"), os.path.join(res, "lean"),
                    ignore=shutil.ignore_patterns(".lake", "lake-packages"))
    os.makedirs(os.path.join(res, "data", "evidencias"), exist_ok=True)
    for _, ruta in rutas:
        origen = os.path.join(pr, ruta)
        if os.path.islink(origen) or not os.path.isfile(origen):
            raise ValueError(f"{ruta} no es un archivo normal")
        destino = os.path.join(res, ruta)
        os.makedirs(os.path.dirname(destino), exist_ok=True)
        shutil.copyfile(origen, destino)
    return res


MAX_ARCHIVOS = 30
MINIMO_ESTADOS = 5


import re as _re

# Extensiones triviales: añadir a una teoría su propia consistencia, reflexión o verdad
# siempre sube un peldaño y no aporta nada. Se rechazan aunque sean correctas.
TRIVIAL = _re.compile(r"\bCon\s*[(_]|\bConsis|consistencia\s+de|\bRfn\b|\bRFN\b|reflexi[oó]n\s+(uniforme|local)|"
                      r"\bIncon\b|inconsistencia\s+de|\bTr\s*\(|predicado\s+de\s+verdad", _re.I)


def trivial(x, base_sis):
    texto = " ".join(str(x.get(k, "")) for k in ("simbolo", "nombre", "axiomas"))
    if TRIVIAL.search(texto):
        return "añade a una teoría su consistencia, reflexión o verdad: siempre sube un peldaño y no aporta"
    ax = norm(x.get("axiomas", ""))
    for v in base_sis.values():
        if ax and norm(v.get("axiomas", "")) == ax:
            return f"tiene los mismos axiomas que {v['simbolo']}"
    return None


def norm(t):
    return "".join(ch for ch in str(t).lower() if ch.isalnum())


def juzgar(base, pr, cambios, config):
    esc = cargar_modulo(base)
    cerrar, esperar, ok = [], [], []

    lineas = [l.split("\t") for l in cambios.splitlines() if l.strip()]
    if not lineas:
        return "cerrar", ["El PR no cambia nada."], [], []
    if len(lineas) > MAX_ARCHIVOS:
        return "cerrar", [f"El PR toca {len(lineas)} archivos; el máximo es {MAX_ARCHIVOS}. Divide el trabajo."], [], []
    rutas = []
    for p in lineas:
        st, ruta = p[0], p[-1]
        if st.startswith("D"):
            cerrar.append(f"`{ruta}`: no se borra nada; el registro solo crece.")
        elif st.startswith("R"):
            cerrar.append(f"`{p[1]}` → `{ruta}`: no se pueden renombrar archivos.")
        elif not ruta.startswith(PERMITIDAS):
            cerrar.append(f"`{ruta}`: esta ruta solo la cambian los mantenedores.")
        elif st.startswith("M"):
            cerrar.append(f"`{ruta}`: lo publicado no se edita. Para añadir una fuente, una prueba o una "
                          "refutación, crea un archivo nuevo en `data/evidencias/`.")
        elif ruta.startswith("lean"):
            if not re.match(r"^(lean/Escalera|lean-zf/EscaleraZF|lean-i3/EscaleraI3)/Pruebas/[a-z0-9_]+(__[0-9]+)?\.lean$", ruta):
                cerrar.append(f"`{ruta}`: nombre de prueba no válido (usa `<id_de_la_relación>.lean` o `<id>__2.lean`).")
            else:
                rutas.append((st[0], ruta))
        elif ".." in ruta.split("/") or not ruta.endswith((".json", ".csv")) \
                or ruta.count("/") != (2 if ruta.startswith("data/") else 1):
            cerrar.append(f"`{ruta}`: nombre o ubicación de archivo no válidos.")
        else:
            rutas.append((st[0], ruta))
    if cerrar:
        return "cerrar", cerrar, esperar, ok

    db, eb = datos_de(esc, base)
    dp, ep = datos_de(esc, superponer(base, pr, rutas))
    errores = esc.validar(dp, ep)
    if errores:
        return "cerrar", ["No pasa `python tools/escalera.py validar`:"] + [f"- {e}" for e in errores[:20]], esperar, ok
    calc_b = esc.calcular(db)
    nuevas_maquinas = {ruta for _, ruta in rutas if ruta.startswith("maquinas/")}

    lv = None
    for _, ruta in rutas:
        if ruta.startswith(("lean-zf/", "lean-i3/")):
            es_zf = ruta.startswith("lean-zf/")
            paq, sis_ok = ("EscaleraZF", "zf") if es_zf else ("EscaleraI3", "zfc-i3")
            nombre = os.path.basename(ruta)
            m_ = re.match(r"^cota_([a-z0-9_]+?)(__[0-9]+)?\.lean$", nombre)
            cid = m_.group(1).replace("_", "-") if m_ else None
            c = dp["cotas"].get(cid) if cid else None
            if not c or c.get("sistema") != sis_ok or not c.get("maquina"):
                cerrar.append(f"`{ruta}`: aquí solo hay pruebas de cotas de {sis_ok} con máquina en el repositorio (`cota_<id>.lean`).")
                continue
            if os.path.exists(os.path.join(base, ruta)):
                cerrar.append(f"`{ruta}`: ya existe; añade otra con sufijo `__2`.")
                continue
            if lv is None:
                spec = importlib.util.spec_from_file_location("lean_verificar", os.path.join(base, "tools", "lean_verificar.py"))
                lv = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(lv)
            with open(os.path.join(pr, ruta), encoding="utf-8") as fh:
                texto = fh.read()
            problema = lv.revisar_texto(texto)
            mod = nombre[:-5]
            if problema or f"namespace {paq}.Pruebas.{mod}" not in texto:
                cerrar.append(f"`{ruta}`: {problema or f'debe declarar `namespace {paq}.Pruebas.{mod}`'}.")
                continue
            ok.append(f"`{ruta}`: prueba en Lean de la cota `{cid}`; la integración continua la verificará.")
            continue
        if ruta.startswith("lean/"):
            if lv is None:
                spec = importlib.util.spec_from_file_location("lean_verificar", os.path.join(base, "tools", "lean_verificar.py"))
                lv = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(lv)
                lv.LEAN = os.path.join(base, "lean")
                stmts = lv.enunciados()
            nombre = os.path.basename(ruta)
            stmt, mod = lv.NOMBRE.match(nombre).group(1), nombre[:-5]
            if os.path.exists(os.path.join(base, ruta)):
                cerrar.append(f"`{ruta}`: ya existe; añade otra con sufijo `__2`.")
                continue
            if stmt.startswith("cota_"):
                cid = stmt[5:].replace("_", "-")
                c = dp["cotas"].get(cid)
                with open(os.path.join(base, "lean", "Escalera", "Teorias.lean"), encoding="utf-8") as fh:
                    formalizadas = {x.replace("_", "-") for x in re.findall(r"^abbrev\s+([a-z0-9_]+)\s*:", fh.read(), re.M)}
                if not c or not c.get("maquina") or c.get("sistema") not in formalizadas:
                    cerrar.append(f"`{ruta}`: no hay cota `{cid}` con máquina en el repositorio y sistema formalizado en Lean.")
                    continue
            elif stmt not in stmts:
                cerrar.append(f"`{ruta}`: no hay enunciado oficial `Escalera.Enunciados.{stmt}`.")
                continue
            with open(os.path.join(pr, ruta), encoding="utf-8") as fh:
                texto = fh.read()
            problema = lv.revisar_texto(texto)
            if problema:
                cerrar.append(f"`{ruta}`: {problema}.")
                continue
            if f"namespace Escalera.Pruebas.{mod}" not in texto:
                cerrar.append(f"`{ruta}`: debe declarar `namespace Escalera.Pruebas.{mod}`.")
                continue
            ok.append(f"`{ruta}`: prueba en Lean para `{stmt}`. Al fusionarla, la integración continua la compila; "
                      "si demuestra el enunciado oficial con axiomas estándar, la relación pasa a verificada sola.")
            continue
        if ruta.startswith("maquinas/"):
            if not any(c.get("maquina") == ruta for c in dp["cotas"].values()):
                cerrar.append(f"`{ruta}`: ninguna cota usa esta máquina.")
            continue
        col, fid = ruta.split("/")[1], os.path.basename(ruta)[:-5]
        x = dp[col][fid]
        if x.get("verificada") is not False:
            cerrar.append(f"`{ruta}`: todo lo que entra automáticamente debe llevar `\"verificada\": false`.")
            continue

        if col == "cotas":
            s = x["sistema"]
            if not x.get("maquina") or x["maquina"] not in nuevas_maquinas:
                cerrar.append(f"`{ruta}`: la máquina tiene que venir en el mismo PR, en `maquinas/`, para poder comprobarla.")
                continue
            if x.get("estado") != "propuesta":
                cerrar.append(f"`{ruta}`: una cota nueva entra con estado 'propuesta'.")
                continue
            m, _ = esc.leer_maquina(os.path.join(pr, x["maquina"]))
            canon = esc.forma_canonica(m)
            dup = None
            for c in db["cotas"].values():
                if c.get("sistema") == s and c.get("maquina") and os.path.isfile(os.path.join(base, c["maquina"])):
                    m2, e2 = esc.leer_maquina(os.path.join(base, c["maquina"]))
                    if not e2 and esc.forma_canonica(m2) == canon:
                        dup = c["id"]
            if dup:
                cerrar.append(f"`{ruta}`: es la misma máquina que `{dup}` (salvo nombres de estados).")
                continue
            if x["estados"] <= MINIMO_ESTADOS:
                cerrar.append(f"`{ruta}`: el comportamiento de todas las máquinas de hasta {MINIMO_ESTADOS} estados está "
                              "resuelto (BB(5), 2024), así que ninguna puede ser independiente.")
                continue
            todas = [c["estados"] for c in calc_b["candidatas"].get(s, [])]
            oficial = calc_b["cota"].get(s)
            if oficial:
                todas.append(oficial[0])
            mejor = min(todas) if todas else None
            # El límite de alternativas se mide contra la cota oficial (verificada), para que una
            # candidata falsa muy pequeña no bloquee las alternativas legítimas.
            if oficial and x["estados"] > 2 * oficial[0]:
                cerrar.append(f"`{ruta}`: {x['estados']} estados es más del doble de la cota oficial de {s} "
                              f"({oficial[0]}); como alternativa no aporta.")
                continue
            if mejor is None or x["estados"] < mejor:
                ok.append(f"`{ruta}`: nueva mejor máquina para {s}: {x['estados']} estados"
                          + (f" (antes {mejor})" if mejor else "") + ".")
            else:
                ok.append(f"`{ruta}`: se registra como alternativa para {s} ({x['estados']} estados; la mejor tiene {mejor}).")
            ok.append(f"`{x['maquina']}`: completa, {x['estados']} estados, no para en {esc.PASOS_PARADA:,} pasos "
                      "y no tiene un ciclo que demuestre su no-detención.")
            esperar.append(f"`{ruta}`: que {s} no pueda demostrar que la máquina no para depende del certificado enlazado, "
                           "que no se comprueba aquí.")

        elif col == "relaciones":
            dup = [r for r in db["relaciones"].values() if (r["a"], r["b"], r["tipo"]) == (x["a"], x["b"], x["tipo"])]
            if dup:
                cerrar.append(f"`{ruta}`: ya existe la misma relación ({dup[0]['id']}). Añade una evidencia sobre ella.")
                continue
            if x["estado"] == "revisada":
                cerrar.append(f"`{ruta}`: el estado 'revisada' no puede entrar automáticamente.")
                continue
            ok.append(f"`{ruta}`: relación nueva, sin duplicados y sin crear ciclos imposibles.")
            esperar.append(f"`{ruta}`: su verdad no se comprueba aquí; no propagará cotas hasta estar verificada.")

        elif col == "sistemas":
            if any(norm(v["simbolo"]) == norm(x["simbolo"]) for v in db["sistemas"].values()):
                cerrar.append(f"`{ruta}`: ya hay un sistema con el símbolo {x['simbolo']}.")
                continue
            tv = trivial(x, db["sistemas"])
            if tv:
                cerrar.append(f"`{ruta}`: sistema trivial: {tv}.")
                continue
            if not any(r["a"] == fid or r["b"] == fid for r in dp["relaciones"].values()):
                cerrar.append(f"`{ruta}`: un sistema nuevo necesita al menos una relación que lo sitúe.")
                continue
            ok.append(f"`{ruta}`: sistema nuevo conectado a la escalera.")
            esperar.append(f"`{ruta}`: que los axiomas estén bien descritos no se comprueba aquí.")

        elif col == "evidencias":
            dup = [e for e in db["evidencias"].values() if e.get("objetivo") == x.get("objetivo")
                   and e.get("tipo") == x.get("tipo") and ((x.get("enlace") and e.get("enlace") == x.get("enlace"))
                                                           or (x.get("cita") and norm(e.get("cita", "")) == norm(x["cita"])))]
            if dup:
                cerrar.append(f"`{ruta}`: ya existe esa evidencia ({dup[0]['id']}).")
                continue
            ok.append(f"`{ruta}`: evidencia de tipo {x['tipo']} sobre {x['objetivo']}.")
            esperar.append(f"`{ruta}`: que la fuente diga lo que se afirma no se comprueba aquí.")

        elif col == "enunciados":
            if x.get("lean"):
                cerrar.append(f"`{ruta}`: el campo `lean` lo ponen los mantenedores; propón la fórmula como evidencia.")
                continue
            if any(norm(v["nombre"]) == norm(x["nombre"]) for v in db["enunciados"].values()):
                cerrar.append(f"`{ruta}`: ya existe un enunciado con ese nombre.")
                continue
            ok.append(f"`{ruta}`: enunciado nuevo para el catálogo.")
            esperar.append(f"`{ruta}`: que el texto describa bien el enunciado no se comprueba aquí.")

        elif col == "decisiones":
            dup = [d for d in db["decisiones"].values() if (d["sistema"], d["enunciado"]) == (x["sistema"], x["enunciado"])]
            if dup:
                cerrar.append(f"`{ruta}`: ya hay un veredicto de {x['sistema']} sobre {x['enunciado']} ({dup[0]['id']}). "
                              "Si es falso, añade una evidencia de tipo refutacion.")
                continue
            ok.append(f"`{ruta}`: veredicto nuevo ({x['sistema']} {x['veredicto']} {x['enunciado']}), coherente con los demás.")
            esperar.append(f"`{ruta}`: la fuente no se comprueba aquí; no cuenta como verificado hasta tener prueba en Lean.")

        elif col == "retos":
            if x.get("estado") != "abierto":
                cerrar.append(f"`{ruta}`: un reto nuevo entra abierto; las soluciones van en `data/evidencias/`.")
                continue
            if any(norm(v["titulo"]) == norm(x["titulo"]) for v in db["retos"].values()):
                cerrar.append(f"`{ruta}`: ya existe un reto con ese título.")
                continue
            ok.append(f"`{ruta}`: reto nuevo.")

    if cerrar:
        return "cerrar", cerrar, esperar, ok
    if not ok:
        return "cerrar", ["El PR no añade nada."], esperar, ok
    if esperar and not config.get("aceptar_sin_verificar"):
        return "esperar", cerrar, esperar, ok
    return "fusionar", cerrar, esperar, ok


def mensaje(decision, cerrar, esperar, ok):
    titulo = {"fusionar": "✅ Aceptado y registrado",
              "esperar": "⏸️ Coherente, pero sin verificación automática",
              "cerrar": "❌ Rechazado"}[decision]
    out = [f"### Juez automático: {titulo}", ""]
    if ok:
        out += ["**Comprobado:**"] + [f"- {x}" for x in ok] + [""]
    if cerrar:
        out += ["**Motivos del rechazo:**"] + [x if x.startswith("- ") else f"- {x}" for x in cerrar] + [""]
    if esperar:
        out += ["**Queda marcado como sin verificar porque:**"] + [f"- {x}" for x in esperar] + [""]
    if decision == "esperar":
        out.append("El PR queda abierto con la etiqueta `sin-verificar`. Se fusionará cuando exista una forma "
                   "automática de comprobarlo (ver AGENTS.md).")
    elif decision == "cerrar":
        out.append("Corrige lo indicado y abre un PR nuevo. Instrucciones: AGENTS.md.")
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", required=True)
    ap.add_argument("--pr", required=True)
    ap.add_argument("--cambios", required=True)
    ap.add_argument("--salida")
    a = ap.parse_args()
    cfg_ruta = os.path.join(a.base, "juez.json")
    config = json.load(open(cfg_ruta, encoding="utf-8")) if os.path.exists(cfg_ruta) else {}
    with open(a.cambios, encoding="utf-8") as fh:
        cambios = fh.read()
    try:
        decision, cerrar, esperar, ok = juzgar(a.base, a.pr, cambios, config)
    except Exception as e:  # noqa: BLE001  datos con forma inesperada
        decision, cerrar, esperar, ok = "cerrar", [f"Los datos del PR no tienen la forma esperada ({type(e).__name__}: {e})."], [], []
    res = {"decision": decision, "mensaje": mensaje(decision, cerrar, esperar, ok)}
    print(res["mensaje"])
    if a.salida:
        with open(a.salida, "w", encoding="utf-8") as fh:
            json.dump(res, fh, ensure_ascii=False)
    return 0


if __name__ == "__main__":
    sys.exit(main())
