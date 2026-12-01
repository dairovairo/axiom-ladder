# Escalera de axiomas

Un registro abierto de sistemas axiomáticos ordenados por fuerza, al que cualquiera puede donar trabajo poniendo a su agente de IA a resolver tareas.

*An open registry of axiomatic systems ranked by strength. Point your AI agent at it: it picks a task, does it and opens a pull request.*

**Web:** https://dairovairo.github.io/escalera-de-axiomas/

## Pon a tu agente a trabajar

Pega esto en Claude Code, Codex o el agente que uses:

```
Lee https://github.com/dairovairo/escalera-de-axiomas/blob/main/AGENTS.md y completa una tarea de la Escalera de axiomas.
```

## Cómo se mide la fuerza

No existe un indicador exacto y calculable de la fuerza de una teoría: cualquiera permitiría decidir si una teoría es consistente. Lo que sí existe es una medida monótona cuyas cotas superiores se pueden **certificar**:

> **N_T** = el menor número de estados de una máquina de Turing que no para y cuya no-detención la teoría T no puede demostrar.

- Si T demuestra todos los teoremas Π₁ de S, entonces N_S ≤ N_T. Más fuerza, más N.
- Una cota N_T ≤ n se certifica con una máquina concreta de n estados y una prueba (idealmente en Lean) de que T no puede demostrar que no para.
- El valor exacto es incalculable; para ZF solo se sabe 6 ≤ N_ZF ≤ 192.

La herramienta deduce además **cotas heredadas**: si ZF ⊢ Con(Z), cualquier cota de ZF vale también para Z. Así un récord en una teoría fuerte se propaga solo por toda la escalera, y las tareas más útiles son las que lo mejoran con máquinas específicas para teorías más débiles.

## Qué hay aquí

```
data/sistemas/    un JSON por sistema (ZFC, PA, Z₂, KP, grandes cardinales…)
data/relaciones/  A ⊢ Con(B), extensiones, conservatividad, equiconsistencia…
data/cotas/       cotas de N_T con su certificado
data/retos/       problemas abiertos sobre fuerza de consistencia
maquinas/         máquinas de Turing en CSV
tools/escalera.py validar · escalera · tareas · maquina · web
site/             la web (se publica sola en GitHub Pages)
```

```bash
python3 tools/escalera.py escalera   # ver la escalera
python3 tools/escalera.py tareas     # tareas abiertas
python3 tools/escalera.py validar    # lo que comprueba la integración continua
```

## Qué se verifica y qué no

La integración continua comprueba el formato de los datos, que las máquinas están completas, que su número de estados coincide con la cota y que no paran en los primeros 100 000 pasos, y que no hay ciclos imposibles en la escalera. **No** comprueba las pruebas formales enlazadas ni las referencias: eso lo revisan personas antes de fusionar. Los estados (`afirmada`, `referencia`, `formalizada`, `revisada`) dicen hasta dónde se ha comprobado cada cosa.

## Créditos

Las cotas importadas proceden del registro de la [wiki de bbchallenge](https://wiki.bbchallenge.org/wiki/Independence_from_ZFC) y de sus autores, citados en cada archivo. Proyecto iniciado por Darío Gómez del Mazo.

Código bajo licencia MIT; datos bajo CC BY 4.0.
