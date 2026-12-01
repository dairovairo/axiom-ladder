#!/usr/bin/env python3
"""Genera lean/Escalera/Cotas.lean: un enunciado oficial `CotaNT` por cada cota de data/cotas/
cuyo sistema ya está formalizado en lean/Escalera/Teorias.lean y cuya máquina está en maquinas/.

La máquina del CSV se traduce a la codificación de Escalera.Maquina: estados numerados desde 1
(el inicial es el de la primera transición), 0 = parar, mueve 1 = derecha y 0 = izquierda.

Uso: python tools/lean_cotas.py [--comprobar]   (con --comprobar falla si el archivo no está al día)
"""
import os, re, sys

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(RAIZ, "tools"))
import escalera  # noqa: E402

DESTINO = os.path.join(RAIZ, "lean", "Escalera", "Cotas.lean")
DESTINO_DEC = os.path.join(RAIZ, "lean", "Escalera", "Decisiones.lean")
VEREDICTO_LEAN = {"demuestra": "Demuestra", "refuta": "Refuta", "independiente": "Independiente"}
DESTINO_ZF = os.path.join(RAIZ, "lean-zf", "EscaleraZF", "Cotas.lean")
SISTEMAS_ZF = {"zf"}
DESTINO_I3 = os.path.join(RAIZ, "lean-i3", "EscaleraI3", "Cotas.lean")
SISTEMAS_I3 = {"zfc-i3"}


def teorias_formalizadas():
    with open(os.path.join(RAIZ, "lean", "Escalera", "Teorias.lean"), encoding="utf-8") as fh:
        return {x.replace("_", "-") for x in re.findall(r"^abbrev\s+([a-z0-9_]+)\s*:\s*ArithmeticTheory", fh.read(), re.M)}


def a_lean(m):
    t, ini = m["tabla"], m["inicial"]
    orden = [ini] + sorted({q for q, _ in t if q != ini}, key=lambda q: [x for x, _ in t].index(q))
    num = {q: i + 1 for i, q in enumerate(orden)}
    filas = []
    for q in orden:
        for s in ("0", "1"):
            e, mv, sig = t[(q, s)]
            filas.append(f"({e}, {1 if mv == 'R' else 0}, {0 if sig == 'H' else num[sig]})")
    return "[" + ", ".join(filas) + "]"


def orden_estados(m):
    t, ini = m["tabla"], m["inicial"]
    return [ini] + sorted({q for q, _ in t if q != ini}, key=lambda q: [x for x, _ in t].index(q))


def a_lean_zf(m):
    """Tabla en el formato del enunciado de ZF: estados desde 0, parada = número de estados."""
    t = m["tabla"]
    orden = orden_estados(m)
    num = {q: i for i, q in enumerate(orden)}
    n = len(orden)
    fila = lambda q, s: (lambda e, mv, sig: f"some ({'true' if e == '1' else 'false'}, "
                         f"{'true' if mv == 'R' else 'false'}, {n if sig == 'H' else num[sig]})")(*t[(q, s)])
    return "[" + ", ".join(f"({fila(q, '0')}, {fila(q, '1')})" for q in orden) + "]"


def generar_zf():
    datos, errores = escalera.cargar_todo()
    partes = ["-- Archivo generado por tools/lean_cotas.py a partir de data/cotas/. No lo edites a mano.",
              "import EscaleraZF.Enunciado", "", "namespace EscaleraZF.Cotas", "open EscaleraZF", ""]
    for cid, c in sorted(datos["cotas"].items()):
        ruta = c.get("maquina")
        if c.get("sistema") not in SISTEMAS_ZF or not ruta or not os.path.isfile(os.path.join(RAIZ, ruta)):
            continue
        m, e = escalera.leer_maquina(os.path.join(RAIZ, ruta))
        if e:
            continue
        lid = cid.replace("-", "_")
        partes += [f"/-- `data/cotas/{cid}.json`: N_ZF ≤ {c['estados']}. -/",
                   f"def maquina_{lid} : Tabla := {a_lean_zf(m)}", "",
                   f"/-- Enunciado oficial de la cota `{cid}`. -/",
                   f"def cota_{lid} : Prop := CotaZF maquina_{lid} {escalera.num_estados(m)}", ""]
    partes += ["end EscaleraZF.Cotas", ""]
    return "\n".join(partes)


def literal_i3(m):
    """Filas `4 * siguiente + 2 * escribe + derecha`, estados desde 0, parada = n."""
    t = m["tabla"]
    orden = orden_estados(m)
    num = {q: i for i, q in enumerate(orden)}
    n = len(orden)
    lit = []
    for q in orden:
        for s in ("0", "1"):
            e, mv, sig = t[(q, s)]
            lit.append(4 * (n if sig == "H" else num[sig]) + 2 * int(e) + (1 if mv == "R" else 0))
    return lit


def generar_i3():
    datos, errores = escalera.cargar_todo()
    partes = ["-- Archivo generado por tools/lean_cotas.py a partir de data/cotas/. No lo edites a mano.",
              "import EscaleraI3.Enunciado", "", "namespace EscaleraI3.Cotas", "open EscaleraI3", ""]
    for cid, c in sorted(datos["cotas"].items()):
        ruta = c.get("maquina")
        if c.get("sistema") not in SISTEMAS_I3 or not ruta or not os.path.isfile(os.path.join(RAIZ, ruta)):
            continue
        m, e = escalera.leer_maquina(os.path.join(RAIZ, ruta))
        if e or escalera.num_estados(m) > 511:
            continue
        lid = cid.replace("-", "_")
        lit = literal_i3(m)
        packed = sum(v << (11 * i) for i, v in enumerate(lit))
        partes += [f"/-- `data/cotas/{cid}.json`: N_ZFC+I3 ≤ {c['estados']}. -/",
                   f"def maquina_{lid} : Array Nat := #[{', '.join(map(str, lit))}]", "",
                   f"def empaquetada_{lid} : Nat := {packed}", "",
                   f"/-- Enunciado oficial de la cota `{cid}`. -/",
                   f"def cota_{lid} : Prop := CotaI3 maquina_{lid} empaquetada_{lid} {escalera.num_estados(m)}", ""]
    partes += ["end EscaleraI3.Cotas", ""]
    return "\n".join(partes)


def generar_decisiones():
    datos, errores = escalera.cargar_todo()
    teorias = teorias_formalizadas()
    partes = ["-- Archivo generado por tools/lean_cotas.py a partir de data/decisiones/. No lo edites a mano.",
              "import Escalera.Referencia", "", "namespace Escalera.Decisiones", "open Escalera", ""]
    for did, d in sorted(datos["decisiones"].items()):
        e = datos["enunciados"].get(d.get("enunciado"), {})
        if d.get("sistema") not in teorias or not e.get("lean") or d.get("veredicto") not in VEREDICTO_LEAN:
            continue
        partes += [f"/-- `data/decisiones/{did}.json`: {d['sistema']} {d['veredicto']} «{e['nombre']}». -/",
                   f"def dec_{did.replace('-', '_')} : Prop := "
                   f"{VEREDICTO_LEAN[d['veredicto']]} {d['sistema'].replace('-', '_')} Referencia.{e['lean']}", ""]
    partes += ["end Escalera.Decisiones", ""]
    return "\n".join(partes)


def generar():
    datos, errores = escalera.cargar_todo()
    teorias = teorias_formalizadas()
    partes = ["-- Archivo generado por tools/lean_cotas.py a partir de data/cotas/. No lo edites a mano.",
              "import Escalera.Maquinas", "", "namespace Escalera.Cotas", "open Escalera", ""]
    for cid, c in sorted(datos["cotas"].items()):
        ruta = c.get("maquina")
        if c.get("sistema") not in teorias or not ruta or not os.path.isfile(os.path.join(RAIZ, ruta)):
            continue
        m, e = escalera.leer_maquina(os.path.join(RAIZ, ruta))
        if e:
            continue
        lid = cid.replace("-", "_")
        partes += [f"/-- `data/cotas/{cid}.json`: N_{c['sistema']} ≤ {c['estados']}. -/",
                   f"def maquina_{lid} : Maquina := {a_lean(m)}", "",
                   f"/-- Enunciado oficial de la cota `{cid}`. -/",
                   f"def cota_{lid} : Prop := CotaNT {c['sistema'].replace('-', '_')} maquina_{lid}", ""]
    partes += ["end Escalera.Cotas", ""]
    return "\n".join(partes)


def main():
    for destino, texto in ((DESTINO, generar()), (DESTINO_DEC, generar_decisiones()), (DESTINO_ZF, generar_zf()),
                           (DESTINO_I3, generar_i3())):
        if "--comprobar" in sys.argv:
            actual = open(destino, encoding="utf-8").read() if os.path.exists(destino) else ""
            if actual != texto:
                print(f"{os.path.relpath(destino, RAIZ)} no está al día: ejecuta python tools/lean_cotas.py")
                return 1
            continue
        with open(destino, "w", encoding="utf-8") as fh:
            fh.write(texto)
        print(f"generado {os.path.relpath(destino, RAIZ)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
