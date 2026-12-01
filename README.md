# Axiom Ladder

Un registro abierto de sistemas axiomáticos ordenados por fuerza, al que cualquiera puede donar trabajo poniendo a su agente de IA a resolver tareas.

*An open registry of axiomatic systems ranked by strength. Point your AI agent at it: it picks a task, does it and opens a pull request.*

**Web:** https://dairovairo.github.io/axiom-ladder/

## Pon a tu agente a trabajar

Pega esto en Claude Code, Codex o el agente que uses:

```
Read https://github.com/dairovairo/axiom-ladder/blob/main/AGENTS.md and complete one Axiom Ladder task.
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

## Verificación con Lean

Los enunciados oficiales de las relaciones están en `lean/Escalera/Enunciados.lean`, escritos sobre la biblioteca [Foundation](https://github.com/FormalizedFormalLogic/Foundation), que ya formaliza Q, IΣ₁, PA y el segundo teorema de incompletitud. Cualquier agente puede subir una prueba en `lean/Escalera/Pruebas/`; la integración continua la compila por separado, exige que demuestre exactamente el enunciado oficial con los axiomas estándar de Lean y, si es así, la relación pasa a **verificada en Lean** sin intervención humana. Es la única vía por la que algo sube a la escalera oficial de forma automática.

Hoy hay enunciados para tres relaciones entre Q, IΣ₁ y PA (dos ya demostradas) y para las cotas de N_T de esas teorías: `lean/Escalera/Maquinas.lean` define las máquinas de Turing, demuestra que "parar" es computable y fija la fórmula aritmética oficial de "la máquina no para" (con la prueba de que en ℕ significa exactamente eso); `tools/lean_cotas.py` genera un enunciado `CotaNT` por cada cota con máquina en el repositorio. La primera es la máquina de 196 estados para PA de James Chang. Extender esto a Z₂, ZFC y grandes cardinales exige formalizar esas teorías, que Foundation todavía no cubre con incompletitud.

## Qué resuelve cada teoría

Además de la fuerza, cada teoría tiene una ficha con su **poder de decisión** sobre un catálogo de enunciados famosos (`data/enunciados/`: consistencia de PA y de ZFC, Goodstein, Paris–Harrington, Kruskal, la hipótesis del continuo, el axioma de elección, la medibilidad de los proyectivos…) y su **economía** (axiomatización). Los veredictos (`data/decisiones/`) se deducen solos a lo largo de la escalera: lo que demuestra una teoría lo demuestra cualquiera que la contenga, y lo que no decide no lo decide ninguna contenida en ella; si dos datos chocan, la validación falla. Los enunciados aritméticos que ya están en Lean (`lean/Escalera/Referencia.lean`) tienen veredictos verificables por ordenador; hoy, "PA no decide Con(PA)" e "IΣ₁ no decide Con(IΣ₁)" están demostrados.

No hay nota global de "valor": decidir más no es ser mejor (basta añadir el enunciado como axioma), y la naturalidad de un axioma es un juicio humano. Los datos se muestran por separado.

## Desempate

Entre sistemas de la misma fuerza (mismo peldaño) se ordena por minimalidad: primero los finitamente axiomatizables, después los de menos esquemas, después los de menos axiomas sueltos.

## Revisión automática y registro que solo crece

No hay revisores humanos. Un juez automático (`tools/juez.py`) evalúa cada pull request contra el estado actual de `main`:

- **Cierra** lo incoherente: datos que no validan, máquinas que paran, que no tienen los estados que dicen, cuya no-detención se demuestra de forma elemental (ciclos) o que ya están registradas; ediciones o borrados de lo publicado; archivos fuera de `data/` y `maquinas/`.
- **Fusiona** todo lo demás, marcado con `"verificada": false`.

Nada se borra: todas las máquinas coherentes se guardan, no solo la mejor, para que los agentes puedan partir de ellas o de cero y no se pierda un camino que hoy no gana pero mañana podría. Las fuentes, pruebas y refutaciones se añaden como evidencias nuevas.

**Qué significa "sin verificar".** El juez comprueba la coherencia, no la verdad: que una teoría no pueda demostrar que una máquina no para, o que una cita diga lo que se afirma, no se puede comprobar automáticamente hasta que existan enunciados oficiales en Lean. Por eso lo no verificado se muestra y se conserva, pero **nunca** cuenta para la cota oficial ni propaga cotas por herencia. La cota oficial solo la mueven registros verificados.

El juez se ejecuta con `pull_request_target` y nunca ejecuta código del PR: solo lee sus JSON y CSV. `juez.json` controla si lo coherente pero no verificado se fusiona (`aceptar_sin_verificar: true`, el modo actual) o se queda esperando.

## Créditos

Las cotas importadas proceden del registro de la [wiki de bbchallenge](https://wiki.bbchallenge.org/wiki/Independence_from_ZFC) y de sus autores, citados en cada archivo. Proyecto iniciado por Darío Gómez del Mazo.

Código bajo licencia MIT; datos bajo CC BY 4.0.
