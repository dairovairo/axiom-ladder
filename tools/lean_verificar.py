#!/usr/bin/env python3
"""Verifica con Lean las pruebas de lean/Escalera/Pruebas/ contra los enunciados oficiales.

Se ejecuta dentro de lean/ después de `lake build`. Cada prueba se compila por separado, así
que una prueba rota o maliciosa solo se invalida a sí misma. Para cada una, un archivo de
comprobación generado aquí exige que el teorema tenga exactamente el tipo del enunciado
oficial y lista sus axiomas: solo se aceptan propext, Classical.choice y Quot.sound.

Uso (desde la raíz del repositorio):
  python tools/lean_verificar.py --salida lean-resultados.json
"""
import argparse, json, os, re, subprocess, sys, tempfile

RAIZ = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(RAIZ, "lean")
PAQUETE = "Escalera"   # lean/ → Escalera; lean-zf/ → EscaleraZF
PERMITIDOS = {"propext", "Classical.choice", "Quot.sound"}
NOMBRE = re.compile(r"^([a-z0-9_]+?)(__[0-9]+)?\.lean$")
PROHIBIDO = re.compile(
    r"#eval|#exit|run_cmd|run_elab|run_meta|\binitialize\b|builtin_initialize|\bunsafe\b|implemented_by|"
    r"@\[\s*extern|\bIO\b|\bSystem\.|\bopaque\b|\baxiom\b|\bmacro\b|\bmacro_rules\b|\bsyntax\b|\belab\b|"
    r"\belab_rules\b|declare_syntax_cat|set_option\s+(debug|trace|maxHeartbeats\s+0)|\bnative_decide\b|"
    r"\bsorry\b|\badmit\b|Lean\.Elab|Lean\.Meta|ofReduceBool|ofNat_le_ofNat_of_lt_unsafe")
IMPORT_OK = re.compile(r"^import\s+(Escalera|EscaleraZF|EscaleraI3|I3_334(Support)?(\.[A-Za-z0-9_]+)*|Foundation(\.[A-Za-z0-9_]+)*|Mathlib(\.[A-Za-z0-9_]+)*|"
                       r"ZF192(Support)?(\.[A-Za-z0-9_]+)*)\s*$")


def enunciados():
    """Nombres de enunciados oficiales: relaciones (r_…) y cotas (cota_…)."""
    out = set()
    for f, pref in (("Enunciados.lean", "r_"), ("Cotas.lean", "cota_"), ("Decisiones.lean", "dec_")):
        ruta = os.path.join(LEAN, PAQUETE, f)
        if os.path.isfile(ruta):
            with open(ruta, encoding="utf-8") as fh:
                out |= set(re.findall(rf"^def\s+({pref}[a-z0-9_]+)\s*:\s*Prop", fh.read(), re.M))
    return out


def espacio(stmt):
    if stmt.startswith("dec_"):
        return f"{PAQUETE}.Decisiones"
    return f"{PAQUETE}.Cotas" if stmt.startswith("cota_") else f"{PAQUETE}.Enunciados"


def objetivo(stmt):
    """('relaciones', id) o ('cotas', id) a partir del nombre del enunciado."""
    if stmt.startswith("cota_"):
        return "cotas", stmt[5:].replace("_", "-")
    if stmt.startswith("dec_"):
        return "decisiones", stmt[4:].replace("_", "-")
    return "relaciones", stmt.replace("_", "-")


def revisar_texto(texto):
    for linea in texto.splitlines():
        if linea.strip().startswith("import ") and not IMPORT_OK.match(linea.strip()):
            return f"import no permitido: {linea.strip()}"
    m = PROHIBIDO.search(re.sub(r"--[^\n]*|/-.*?-/", "", texto, flags=re.S))
    if m:
        return f"construcción no permitida en una prueba: {m.group(0)}"
    return None


def lake_lean_path():
    r = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, capture_output=True, text=True, check=True)
    return r.stdout.strip()


def verificar(timeout=900):
    stmts = enunciados()
    # Lean busca el paquete `Escalera` en el primer directorio de LEAN_PATH que lo contenga,
    # así que las pruebas compiladas van junto a la biblioteca, en su misma carpeta de salida.
    salida = os.path.join(LEAN, ".lake", "build", "lib", "lean")
    os.makedirs(os.path.join(salida, PAQUETE, "Pruebas"), exist_ok=True)
    env = {**os.environ, "LEAN_PATH": lake_lean_path()}
    tmpdir = os.path.join(LEAN, ".lake", "comprobaciones")
    os.makedirs(tmpdir, exist_ok=True)
    res = {}
    carpeta = os.path.join(LEAN, PAQUETE, "Pruebas")
    if not os.path.isdir(carpeta):
        return {"enunciados": [], "pruebas": {}, "cotas": {}}
    for f in sorted(os.listdir(carpeta)):
        m = NOMBRE.match(f)
        if not m:
            continue
        mod, stmt = f[:-5], m.group(1)
        col, oid = objetivo(stmt)
        info = {"archivo": f"{os.path.relpath(carpeta, RAIZ)}/{f}", "objetivo": f"{col}/{oid}", "ok": False}
        res.setdefault(col, {}).setdefault(oid, []).append(info)
        if stmt not in stmts:
            info["error"] = f"no hay enunciado oficial {espacio(stmt)}.{stmt}"
            continue
        with open(os.path.join(carpeta, f), encoding="utf-8") as fh:
            texto = fh.read()
        problema = revisar_texto(texto)
        if problema:
            info["error"] = problema
            continue
        if f"namespace {PAQUETE}.Pruebas.{mod}" not in texto:
            info["error"] = f"el archivo debe declarar `namespace {PAQUETE}.Pruebas.{mod}`"
            continue
        olean = os.path.join(salida, PAQUETE, "Pruebas", mod + ".olean")
        try:
            r = subprocess.run(["lean", "-o", olean, os.path.join(carpeta, f)], cwd=LEAN, env=env,
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            info["error"] = f"no compila en {timeout} s"
            continue
        if r.returncode != 0:
            info["error"] = "no compila: " + (r.stdout + r.stderr).strip()[-1500:]
            continue
        with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, dir=tmpdir) as ch:
            ch.write(f"import {PAQUETE}.Pruebas.{mod}\n\n"
                     f"example : {espacio(stmt)}.{stmt} := {PAQUETE}.Pruebas.{mod}.prueba\n\n"
                     f"#print axioms {PAQUETE}.Pruebas.{mod}.prueba\n")
            comprobacion = ch.name
        try:
            r = subprocess.run(["lean", comprobacion], cwd=LEAN, env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            info["error"] = "la comprobación no termina"
            continue
        finally:
            os.unlink(comprobacion)
        texto_r = r.stdout + r.stderr
        if r.returncode != 0:
            info["error"] = "el teorema `prueba` no demuestra el enunciado oficial: " + texto_r.strip()[-1500:]
            continue
        if "does not depend on any axioms" in texto_r:
            axiomas = []
        else:
            mm = re.search(r"depends on axioms:\s*\[([^\]]*)\]", texto_r)
            if not mm:
                info["error"] = "no se pudo leer la lista de axiomas"
                continue
            axiomas = [a.strip() for a in mm.group(1).split(",") if a.strip()]
        info["axiomas"] = axiomas
        extra = [a for a in axiomas if a not in PERMITIDOS]
        if extra:
            info["error"] = f"usa axiomas no permitidos: {', '.join(extra)}"
            continue
        info["ok"] = True
    return {"enunciados": sorted(f"{objetivo(s)[0]}/{objetivo(s)[1]}" for s in stmts),
            "pruebas": res.get("relaciones", {}), "cotas": res.get("cotas", {}), "decisiones": res.get("decisiones", {})}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--salida", default=os.path.join(RAIZ, "lean-resultados.json"))
    ap.add_argument("--proyecto", default="lean", help="lean, lean-zf o lean-i3")
    a = ap.parse_args()
    global LEAN, PAQUETE
    LEAN = os.path.join(RAIZ, a.proyecto)
    PAQUETE = {"lean": "Escalera", "lean-zf": "EscaleraZF", "lean-i3": "EscaleraI3"}[a.proyecto]
    out = verificar()
    with open(a.salida, "w", encoding="utf-8") as fh:
        json.dump(out, fh, ensure_ascii=False, indent=2)
    for clave in ("pruebas", "cotas", "decisiones"):
        for oid, ps in out[clave].items():
            for p in ps:
                print(("✔" if p["ok"] else "✘"), oid, p["archivo"], p.get("error", ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
