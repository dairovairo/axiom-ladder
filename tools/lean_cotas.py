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
    texto = generar()
    if "--comprobar" in sys.argv:
        actual = open(DESTINO, encoding="utf-8").read() if os.path.exists(DESTINO) else ""
        if actual != texto:
            print("lean/Escalera/Cotas.lean no está al día: ejecuta python tools/lean_cotas.py")
            return 1
        return 0
    with open(DESTINO, "w", encoding="utf-8") as fh:
        fh.write(texto)
    print(f"generado {os.path.relpath(DESTINO, RAIZ)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
