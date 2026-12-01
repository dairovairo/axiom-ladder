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
import argparse, importlib.util, json, os, shutil, sys, tempfile

PERMITIDAS = ("data/sistemas/", "data/relaciones/", "data/retos/", "data/cotas/", "maquinas/")
ORDEN_REL = {"afirmada": 0, "referencia": 1, "formalizada": 2, "revisada": 3}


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
    shutil.copytree(os.path.join(base, "site"), os.path.join(res, "site"))
    for _, ruta in rutas:
        origen = os.path.join(pr, ruta)
        if os.path.islink(origen) or not os.path.isfile(origen):
            raise ValueError(f"{ruta} no es un archivo normal")
        destino = os.path.join(res, ruta)
        os.makedirs(os.path.dirname(destino), exist_ok=True)
        shutil.copyfile(origen, destino)
    return res


def juzgar(base, pr, cambios, config):
    esc = cargar_modulo(base)
    cerrar, esperar, ok = [], [], []

    lineas = [l.split("\t") for l in cambios.splitlines() if l.strip()]
    if not lineas:
        return "cerrar", ["El PR no cambia nada."], [], []
    rutas = []
    for p in lineas:
        st, ruta = p[0], p[-1]
        if st.startswith("D"):
            cerrar.append(f"`{ruta}`: no se pueden borrar archivos.")
        elif st.startswith("R"):
            cerrar.append(f"`{p[1]}` → `{ruta}`: no se pueden renombrar archivos.")
        elif not ruta.startswith(PERMITIDAS):
            cerrar.append(f"`{ruta}`: esta ruta solo la cambian los mantenedores.")
        elif ".." in ruta.split("/") or not ruta.endswith((".json", ".csv")) or ruta.count("/") != (2 if ruta.startswith("data/") else 1):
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
    calc_b, calc_p = esc.calcular(db), esc.calcular(dp)
    if calc_p["ciclo"]:
        return "cerrar", ["La escalera quedaría con un ciclo imposible."], esperar, ok

    for st, ruta in rutas:
        if ruta.startswith("maquinas/"):
            usada = any(c.get("maquina") == ruta for c in dp["cotas"].values())
            if st != "A":
                cerrar.append(f"`{ruta}`: las máquinas ya publicadas no se modifican; sube una nueva.")
            elif not usada:
                cerrar.append(f"`{ruta}`: ninguna cota usa esta máquina.")
            continue
        col, fid = ruta.split("/")[1], os.path.basename(ruta)[:-5]
        nuevo, viejo = dp[col].get(fid), db[col].get(fid)

        if col == "cotas":
            if viejo is not None:
                cerrar.append(f"`{ruta}`: las cotas publicadas son inmutables; añade una nueva.")
                continue
            s = nuevo["sistema"]
            antes = calc_b["cota"].get(s)
            if antes and nuevo["estados"] >= antes[0]:
                cerrar.append(f"`{ruta}`: {nuevo['estados']} estados no mejora la cota actual de {s} (≤ {antes[0]}).")
                continue
            if not nuevo.get("maquina"):
                esperar.append(f"`{ruta}`: la máquina no está en el repositorio, así que no se puede comprobar aquí.")
                continue
            ok.append(f"`{ruta}`: mejora N_T de {s} a ≤ {nuevo['estados']}" + (f" (antes ≤ {antes[0]})" if antes else "")
                      + "; la máquina está completa, tiene ese número de estados y no para en 100 000 pasos.")
            esperar.append(f"`{ruta}`: falta verificar automáticamente que el sistema no puede demostrar que la máquina no para "
                           "(hace falta un enunciado oficial en Lean para este sistema).")

        elif col == "relaciones":
            if viejo is None:
                dup = [r for r in db["relaciones"].values()
                       if (r["a"], r["b"], r["tipo"]) == (nuevo["a"], nuevo["b"], nuevo["tipo"])]
                if dup:
                    cerrar.append(f"`{ruta}`: ya existe la misma relación ({dup[0]['id']}).")
                    continue
                if nuevo["estado"] == "revisada":
                    cerrar.append(f"`{ruta}`: el estado 'revisada' solo lo ponen los mantenedores.")
                    continue
                esperar.append(f"`{ruta}`: relación nueva; su verdad no se puede comprobar automáticamente todavía.")
            else:
                inmut = [k for k in ("a", "b", "tipo") if nuevo.get(k) != viejo.get(k)]
                if inmut:
                    cerrar.append(f"`{ruta}`: no se puede cambiar {', '.join(inmut)} de una relación existente.")
                    continue
                if ORDEN_REL.get(nuevo["estado"], 0) < ORDEN_REL.get(viejo["estado"], 0):
                    cerrar.append(f"`{ruta}`: baja el estado de {viejo['estado']} a {nuevo['estado']}. "
                                  "Si crees que la relación es falsa, abre un issue con la fuente.")
                    continue
                if nuevo["estado"] == "revisada" and viejo["estado"] != "revisada":
                    cerrar.append(f"`{ruta}`: el estado 'revisada' solo lo ponen los mantenedores.")
                    continue
                perdidas = [x for x in viejo.get("referencias", []) if x not in nuevo.get("referencias", [])]
                if perdidas:
                    cerrar.append(f"`{ruta}`: elimina referencias existentes.")
                    continue
                if nuevo == viejo:
                    continue
                if ORDEN_REL[nuevo["estado"]] == ORDEN_REL[viejo["estado"]] and nuevo.get("referencias") == viejo.get("referencias") \
                        and nuevo.get("enlace") == viejo.get("enlace"):
                    cerrar.append(f"`{ruta}`: el cambio no añade estado, referencias ni enlace.")
                    continue
                esperar.append(f"`{ruta}`: {viejo['estado']} → {nuevo['estado']}; la referencia o la prueba enlazada "
                               "no se pueden comprobar automáticamente todavía.")

        elif col == "sistemas":
            if viejo is not None:
                esperar.append(f"`{ruta}`: cambio en un sistema existente.")
                continue
            conectado = any(r["a"] == fid or r["b"] == fid for r in dp["relaciones"].values())
            if not conectado:
                cerrar.append(f"`{ruta}`: un sistema nuevo necesita al menos una relación que lo sitúe.")
                continue
            esperar.append(f"`{ruta}`: sistema nuevo; que los axiomas estén bien descritos no se comprueba automáticamente.")

        elif col == "retos":
            if viejo and viejo.get("estado") == "abierto" and nuevo.get("estado") == "resuelto":
                esperar.append(f"`{ruta}`: marcar un reto como resuelto exige comprobar la prueba.")
            else:
                esperar.append(f"`{ruta}`: cambio en retos.")

    if cerrar:
        return "cerrar", cerrar, esperar, ok
    if not esperar and ok:
        return "fusionar", cerrar, esperar, ok
    if esperar and config.get("aceptar_sin_verificar"):
        return "fusionar", cerrar, esperar, ok
    if not esperar and not ok:
        return "cerrar", ["El PR no cambia ningún dato."], esperar, ok
    return "esperar", cerrar, esperar, ok


def mensaje(decision, cerrar, esperar, ok):
    titulo = {"fusionar": "✅ Aceptado automáticamente",
              "esperar": "⏸️ Coherente, pero sin verificación automática",
              "cerrar": "❌ Rechazado"}[decision]
    out = [f"### Juez automático: {titulo}", ""]
    if ok:
        out += ["**Comprobado:**"] + [f"- {x}" for x in ok] + [""]
    if cerrar:
        out += ["**Motivos del rechazo:**"] + [x if x.startswith("- ") else f"- {x}" for x in cerrar] + [""]
    if esperar:
        out += ["**No verificable automáticamente:**"] + [f"- {x}" for x in esperar] + [""]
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
