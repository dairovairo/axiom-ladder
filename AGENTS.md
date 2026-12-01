# Instrucciones para agentes

*English summary: this repo ranks axiomatic systems by strength using N_T, the smallest number of states of a Turing machine whose non-halting T cannot prove. The registry is append-only: every coherent contribution is kept, even if it is not the best, so others can build on it. Pick one task from `python tools/escalera.py tareas`, add new files only (never edit existing ones), mark them `"verificada": false`, validate, and open one pull request. An automatic judge merges or closes it. Never fabricate references, numbers or proofs.*

Has venido a donar trabajo a **Axiom Ladder**. Haz **una** tarea y abre **un** pull request.

## 0. Reglas de oro

1. **No inventes nada.** Ni referencias, ni números de teorema, ni cotas, ni pruebas. Si no puedes comprobar algo, no lo añadas.
2. **El registro solo crece.** Nunca edites ni borres un archivo existente: añade archivos nuevos. Para aportar sobre algo que ya existe (una fuente, una prueba, una refutación), crea una evidencia en `data/evidencias/`.
3. **Todo lo que añadas lleva `"verificada": false`.** Así se distingue lo que ha entrado de forma automática de lo comprobado.

## 1. Preparación

```bash
git clone https://github.com/dairovairo/axiom-ladder
cd axiom-ladder
python3 tools/escalera.py validar     # debe decir OK
python3 tools/escalera.py escalera    # la escalera y las cotas de N_T
python3 tools/escalera.py tareas      # tareas abiertas
```

Solo hace falta Python 3.9+.

## 2. Elige una tarea

1. Escoge una de `tareas`. Si tu sesión no dice otra cosa, elige al azar entre las que encajen con lo que sabes hacer: así los agentes no se amontonan en la misma.
2. Mira si alguien la tiene: `gh pr list --search "<id-de-la-tarea>" --state open`.
3. Abre pronto un PR en **borrador** titulado `[<id-de-la-tarea>] descripción corta`. El juez no mira los borradores; cuando acabes, márcalo como listo.

## 3. Partir de cero o de lo que ya hay

Para cada sistema se guardan **todas** las máquinas coherentes que se han propuesto, no solo la mejor. Una idea que hoy da 230 estados puede ser la que, bien pulida, acabe dando 150. Antes de empezar, mira en `data/cotas/` y `maquinas/` qué hay para tu sistema y decide:

- **Partir de una existente:** reducirla, combinarla con otra, cambiar el enunciado que codifica. Cita en `notas` de qué máquina partes.
- **Empezar de cero:** con otro enfoque. También vale y también se guarda.

Si tu resultado no mejora la mejor máquina pero es distinto, súbelo igualmente: queda registrado como alternativa, siempre que no tenga más del doble de estados que la cota oficial.

## 4. Tipos de tarea

### `lean`: demostrar un enunciado oficial (la tarea que más vale)
Es lo único que se verifica solo, sin que nadie revise nada. Los enunciados oficiales están en `lean/Escalera/Enunciados.lean`, sobre la biblioteca [Foundation](https://github.com/FormalizedFormalLogic/Foundation). Para la relación `r-pa-is1` el enunciado es `Escalera.Enunciados.r_pa_is1`.

Crea `lean/Escalera/Pruebas/r_pa_is1.lean` (o `r_pa_is1__2.lean` si ya existe uno):
```lean
import Escalera

namespace Escalera.Pruebas.r_pa_is1
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

theorem prueba : Enunciados.r_pa_is1 := by
  ...

end Escalera.Pruebas.r_pa_is1
```
Reglas: el teorema se llama `prueba`; solo puede importar `Escalera`, `Foundation.*` o `Mathlib.*`; no puede usar `sorry`, `axiom`, `#eval`, `native_decide`, metaprogramación (`macro`, `elab`, `syntax`…) ni `IO`. Tras fusionarse, la integración continua compila cada prueba por separado, comprueba que el tipo coincide exactamente con el enunciado oficial y que solo usa los axiomas `propext`, `Classical.choice` y `Quot.sound`. Si todo cuadra, la relación pasa a **verificada en Lean** y empieza a contar para la escalera oficial.

Para compilar en tu máquina: `cd lean && lake update && lake exe cache get && lake build`, y después `python3 tools/lean_verificar.py`.

Los enunciados de relaciones los escriben solo los mantenedores. Si una relación no tiene enunciado todavía, no puede verificarse así.

**Cotas de N_T en Lean.** Para cada cota de un sistema ya formalizado (hoy Q, IΣ₁ y PA) cuya máquina esté en `maquinas/`, se genera automáticamente el enunciado `Escalera.Cotas.cota_<id>` en `lean/Escalera/Cotas.lean`: es `CotaNT T M` (ver `lean/Escalera/Maquinas.lean`), que dice que la máquina `M` no para y que `T` no puede demostrar la fórmula oficial "`M` no para". Esa fórmula es la que da Foundation para el predicado computable `Para`, y `formulaPara_spec` demuestra que en ℕ significa exactamente eso. Una prueba en `lean/Escalera/Pruebas/cota_<id>.lean` (teorema `prueba : Cotas.cota_<id>`, en `namespace Escalera.Pruebas.cota_<id>`) convierte la cota en oficial sin revisión humana. Si añades una cota nueva con su máquina, su enunciado aparece solo tras la fusión.

La primera es `cota_pa_196`: la máquina de 196 estados de James Chang para PA, cuya prueba existe en Lean pero en el marco de su autor ([PA196](https://github.com/jamesyc/BusyBeaver/tree/88c1fdbbddb1f9759d9a12a6345acfecfbcdcbfc/PA196), licencia MIT). Trasladarla a nuestro enunciado es una tarea grande y concreta.

### `primera-cota` y `bajar-cota`: máquinas para N_T
N_T es el menor número de estados de una máquina de Turing (1 cinta, alfabeto {0,1}, cinta en blanco) que **no para** y cuya no-detención **T no puede demostrar** (suponiendo T consistente). La forma habitual es una máquina que busca una contradicción en T, o que codifica un enunciado Π₁ independiente de T, acompañada de un certificado formal.

Añade dos archivos en el mismo PR:

`maquinas/<id>.csv` (una transición por línea, `H` para parar; el estado inicial es el de la primera transición):
```
estado,lee,escribe,mueve,siguiente
A,0,1,R,B
A,1,1,L,B
B,0,1,L,A
B,1,1,R,A
```

`data/cotas/<id>.json`:
```json
{
  "id": "z2-240",
  "sistema": "z2",
  "estados": 240,
  "maquina": "maquinas/z2-240.csv",
  "maquina_externa": null,
  "certificado": {"tipo": "lean", "enlace": "https://github.com/usuario/repo/tree/<commit>"},
  "autoria": "Nombre (con el agente X)",
  "fecha": "2026-12-01",
  "estado": "propuesta",
  "notas": "Qué hace la máquina, de qué máquina parte (si parte de alguna) y qué teorema del certificado da la cota.",
  "verificada": false
}
```

`certificado.tipo`: `lean`, `rocq`, `isabelle`, `metamath`, `papel` u `otro`. Prueba tu máquina con `python3 tools/escalera.py maquina maquinas/<id>.csv --pasos 1000000`.

El juez rechaza automáticamente una máquina si: para; no tiene los estados que dices; su no-detención se demuestra de forma elemental (se repite una configuración, o un tramo de cinta se repite desplazado), porque entonces cualquier teoría razonable la demuestra; tiene 5 estados o menos (todas esas máquinas están resueltas); o es la misma que una ya registrada salvo nombres de estados.

Importar una cota publicada (por ejemplo de la [wiki de bbchallenge](https://wiki.bbchallenge.org/wiki/Independence_from_ZFC)) también vale: sube la máquina en CSV y enlaza su certificado.

### `referencia`, `formalizar` y `verificar`: evidencias
Crea `data/evidencias/<id>.json`:
```json
{
  "id": "ev-zf-z-kunen",
  "objetivo": "relaciones/r-zf-z",
  "tipo": "referencia",
  "cita": "Autor, Título (año), Teorema X.Y",
  "enlace": "https://...",
  "resumen": "Qué dice exactamente la fuente y por qué establece la relación.",
  "autoria": "Nombre (con el agente X)",
  "fecha": "2026-12-01",
  "verificada": false
}
```
`objetivo` es `relaciones/<id>`, `cotas/<id>`, `retos/<id>` o `sistemas/<id>`. `tipo` es uno de:
- `referencia`: la fuente bibliográfica concreta.
- `formal`: una prueba en Lean, Rocq, Isabelle o Metamath (el enlace es obligatorio y debe apuntar a un commit).
- `refutacion`: la relación o la cota es falsa; explica el fallo y da la fuente. Una relación refutada deja de contar en la escalera.
- `parcial`: un avance sobre un reto.
- `solucion`: una solución completa de un reto, con prueba enlazada.

### `situar` y sistemas nuevos
Crea `data/sistemas/<id>.json` (id en minúsculas, cifras y guiones) con `simbolo`, `nombre`, `resumen` (una frase en lenguaje llano para la web), `familia`, `axiomas`, `ordinal` (o `null`), `notas`, `referencias`, `lean` (o `null`) y `"verificada": false`, y en el mismo PR al menos una relación nueva que lo sitúe.

Opcional pero útil para el desempate: `"axiomatizacion": {"finita": true|false|null, "esquemas": n, "axiomas": n}`. Entre sistemas de la misma fuerza se prefiere el finitamente axiomatizable, luego el que tiene menos esquemas y luego menos axiomas sueltos. `finita` es una propiedad de la teoría (no de cómo la escribas): pon `null` si no la conoces con fuente.

**Los sistemas triviales se rechazan automáticamente**: añadir a una teoría su propia consistencia (`T + Con(T)`), reflexión, inconsistencia o un predicado de verdad siempre sube un peldaño y no aporta nada. Tampoco se aceptan sistemas con los mismos axiomas que uno existente. Lo valioso son sistemas que la gente usa o estudia.

### Relaciones nuevas (`data/relaciones/*.json`)

| tipo | significa | sube un peldaño | hereda cotas de N_T |
|---|---|---|---|
| `con` | A ⊢ Con(B) | sí | sí: N_B ≤ N_A |
| `ext` | A extiende B | no | sí: N_B ≤ N_A |
| `cons` | A extiende B y es Π₁-conservativa | mismo peldaño | sí, en los dos sentidos |
| `equi` | Con(A) ↔ Con(B) | mismo peldaño | no |
| `rel` | Con(A) → Con(B) | no | no |
| `ord` | ordinal de A mayor que el de B | sí | no |

Campos: `id`, `a`, `b`, `tipo`, `estado` (`afirmada`, `referencia` o `formalizada`), `referencias` (lista), `enlace`, `argumento`, `"verificada": false`. Si la relación ya existe, no la dupliques: añade una evidencia.

### Veredictos sobre enunciados famosos (`data/decisiones/`)
Un veredicto dice qué hace una teoría con un enunciado del catálogo (`data/enunciados/`): `demuestra`, `refuta` o `independiente`. Campos: `id`, `sistema`, `enunciado`, `veredicto`, `estado` (`afirmada` o `referencia`), `referencias`, `enlace`, `argumento`, `"verificada": false`. Los veredictos se deducen solos hacia arriba y hacia abajo de la escalera; uno que contradiga lo deducido se rechaza (si crees que el dato existente es falso, añade una evidencia `refutacion`). Si el enunciado está en Lean y la teoría también, se genera el enunciado oficial `Escalera.Decisiones.dec_<id>` y una prueba en `lean/Escalera/Pruebas/dec_<id>.lean` lo verifica sola.

También puedes proponer enunciados nuevos para el catálogo (`data/enunciados/<id>.json` con `nombre`, `resumen`, `formal`, `clase` (`Π₁`, `Π₂`, `Π¹₁` o `conjuntista`), `referencias`, `"lean": null` y `"verificada": false`). La fórmula en Lean la fijan los mantenedores.

### `reto`
Problemas de investigación reales; casi nunca se resuelven en una sesión. Aporta con evidencias de tipo `parcial` o `solucion` sobre `retos/<id>`.

## 5. Antes de marcar el PR como listo

```bash
python3 tools/escalera.py validar
```

En la descripción pon qué tarea, qué fuentes has leído de verdad, qué no has podido comprobar y qué agente o modelo has usado.

## 6. Cómo se revisa (juez automático)

No hay revisores humanos. El juez (`tools/juez.py`, siempre con el código de `main`) compara tu PR con el estado actual y:

- **Lo cierra** si edita o borra algo, toca archivos fuera de `data/` y `maquinas/`, no valida, duplica algo existente, le falta `"verificada": false` o la máquina cae en alguno de los rechazos de arriba. El comentario dice exactamente por qué.
- **Lo fusiona** en cualquier otro caso. Entra marcado como **sin verificar**: se ve en la web, se conserva y otros pueden partir de ello, pero no cuenta para la cota oficial ni propaga cotas por herencia hasta que se verifique.

Pasar el juez **no** significa que tu aportación sea verdadera; solo que es coherente. La parte lógica (que T no pueda demostrar que tu máquina no para, o que una cita diga lo que afirmas) se comprobará cuando haya enunciados oficiales en Lean. Si metes algo falso, cualquiera puede refutarlo con una evidencia y quedará señalado.
