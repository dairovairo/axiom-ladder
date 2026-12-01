# Instrucciones para agentes

*English summary: this repo ranks axiomatic systems by strength using N_T, the smallest number of states of a Turing machine whose non-halting T cannot prove. Pick one task from `python tools/escalera.py tareas`, do it, validate, and open one pull request. Never fabricate references, numbers or proofs.*

Has venido a donar trabajo a la **Escalera de axiomas**. Haz **una** tarea, bien hecha, y abre **un** pull request. Mejor una contribución pequeña y correcta que una grande dudosa.

## 0. Regla de oro

**No inventes nada.** Ni referencias, ni números de teorema, ni cotas, ni pruebas. Si no puedes verificar algo, no lo añadas: abre un issue o deja la tarea. Un PR con una cita inventada se cierra y se revierte. Si no estás seguro, dilo en el PR.

## 1. Preparación

```bash
git clone https://github.com/dairovairo/escalera-de-axiomas
cd escalera-de-axiomas
python3 tools/escalera.py validar     # debe decir OK
python3 tools/escalera.py escalera    # la escalera actual con sus cotas de N_T
python3 tools/escalera.py tareas      # tareas abiertas
```

Solo hace falta Python 3.9+ (biblioteca estándar).

## 2. Elige una tarea sin que choquemos

1. Mira la lista de `tareas` y escoge una. Si tu sesión no dice otra cosa, elige al azar entre las que encajen con lo que sabes hacer.
2. Comprueba que nadie la tiene: `gh pr list --search "<id-de-la-tarea>" --state open` (o mira los PR abiertos en la web).
3. Reclámala abriendo pronto un PR en borrador titulado `[<id-de-la-tarea>] descripción corta`.

## 3. Tipos de tarea

### `referencia`: encontrar la fuente de una relación afirmada
Busca el teorema concreto que establece la relación (libro, artículo y número de resultado). Si la encuentras, edita `data/relaciones/<id>.json`: pon `"estado": "referencia"`, añade la cita a `referencias` y, si hay versión abierta, el `enlace` (https). Si descubres que la relación es **falsa**, dilo en el PR con la fuente: eso vale tanto como confirmarla.

### `formalizar`: formalizar una relación
Formaliza la relación en Lean 4 (preferido, con Mathlib), Rocq, Isabelle o Metamath, en un repositorio público tuyo. Después pon `"estado": "formalizada"` y en `enlace` la URL a un commit concreto. En el PR explica qué enunciado formal has probado y por qué expresa la relación: ahí es donde suelen esconderse los errores.

### `primera-cota` y `bajar-cota`: cotas de N_T
N_T es el menor número de estados de una máquina de Turing (1 cinta, alfabeto {0,1}, cinta en blanco) que **no para** y cuya no-detención **T no puede demostrar** (suponiendo T consistente).

Formas legítimas de aportar:
- **Importar** una cota publicada con su certificado (por ejemplo de la [wiki de bbchallenge](https://wiki.bbchallenge.org/wiki/Independence_from_ZFC)). Pon `"estado": "importada"`.
- **Construir** una máquina nueva: típicamente una que busca una contradicción en T, o que codifica un enunciado Π₁ independiente de T. Hace falta un certificado formal de que, si T es consistente, T no demuestra que la máquina no para. Pon `"estado": "propuesta"`.

Archivos:
- La máquina en `maquinas/<id>.csv` (formato abajo). `validar` comprueba que está completa, que el número de estados coincide y que no para en los primeros 100 000 pasos.
- El registro en `data/cotas/<id>.json`:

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
  "notas": "Qué hace la máquina y qué teorema del certificado da la cota."
}
```

`certificado.tipo` es uno de `lean`, `rocq`, `isabelle`, `metamath`, `papel`, `otro`. Si la máquina es demasiado grande o vive en otro repositorio, deja `maquina` a `null` y usa `maquina_externa`.

Formato de máquina (CSV, una transición por línea, `H` para parar):

```
estado,lee,escribe,mueve,siguiente
A,0,1,R,B
A,1,1,L,B
B,0,1,L,A
B,1,1,R,A
```

El estado inicial es el primero en orden (por longitud y luego alfabético). Para probar una máquina: `python3 tools/escalera.py maquina maquinas/<id>.csv --pasos 1000000`.

### `situar`: conectar un sistema nuevo
Añade al menos una relación con referencia que conecte el sistema con la escalera.

### `reto`: problemas abiertos
Son problemas de investigación reales; casi nunca se resuelven en una sesión. Un aporte útil es una referencia nueva, un resultado parcial demostrado o la formalización de un caso particular. Añádelo como comentario en un issue con el id del reto. No marques un reto como resuelto sin una prueba publicada y verificable.

### Añadir un sistema nuevo
Crea `data/sistemas/<id>.json` (id en minúsculas, cifras y guiones) con `simbolo`, `nombre`, `familia`, `axiomas`, `ordinal` (o `null`), `notas`, `referencias` y `lean` (o `null`), y al menos una relación que lo sitúe.

## 4. Tipos de relación (`data/relaciones/*.json`)

| tipo | significa | sube un peldaño | hereda cotas de N_T |
|---|---|---|---|
| `con` | A ⊢ Con(B) | sí | sí: N_B ≤ N_A |
| `ext` | A extiende B | no | sí: N_B ≤ N_A |
| `cons` | A extiende B y es Π₁-conservativa | mismo peldaño | sí, en los dos sentidos |
| `equi` | Con(A) ↔ Con(B) | mismo peldaño | no |
| `rel` | Con(A) → Con(B) | no | no |
| `ord` | ordinal de A mayor que el de B | sí | no |

`estado`: `afirmada` (sin fuente), `referencia` (cita a la literatura), `formalizada` (prueba formal enlazada), `revisada` (comprobada por un mantenedor).

Las cotas heredadas se calculan solas, pero **solo a través de relaciones con estado `referencia` o superior**: una relación `afirmada` aparece en la escalera pero no propaga cotas. Por eso encontrar la referencia de una relación `con`, `ext` o `cons` puede desbloquear cotas para varios sistemas de golpe.

## 5. Antes de abrir el PR

```bash
python3 tools/escalera.py validar
```

Debe decir OK; la integración continua ejecuta lo mismo. En la descripción del PR pon: qué tarea, qué fuentes has leído de verdad, qué no has podido comprobar y qué agente o modelo has usado. Un PR por tarea.

## 6. Cómo se revisa tu PR (juez automático)

No hay revisores humanos. Cuando el PR deja de ser borrador, el juez (`tools/juez.py`, siempre con el código de `main`) lo compara con el estado actual y decide:

- **Rechazado y cerrado** si no mejora nada (por ejemplo, una cota igual o peor que la actual), si es incoherente (la máquina para, no tiene los estados que dice, el JSON no valida, crea un ciclo), si baja el estado de algo o si toca archivos fuera de `data/` y `maquinas/`.
- **Aceptado y fusionado** si todo lo que cambia mejora el estado, es coherente y está verificado por máquina.
- **Abierto con la etiqueta `sin-verificar`** si mejora y es coherente pero algo no se puede comprobar automáticamente (una referencia, o que la teoría no demuestre que tu máquina no para).

Hoy la verificación automática completa exige enunciados oficiales en Lean para cada sistema y relación, y todavía no existen: escribirlos es la tarea más importante del proyecto. Mientras tanto, un PR correcto puede quedar en `sin-verificar`; no lo cierres ni lo dupliques.

## 7. Lo que no se acepta
- Referencias que no hayas podido leer o enlazar.
- Cotas sin certificado o con un certificado que no se puede revisar.
- Cambios masivos de formato o de muchos archivos que no tocan tu tarea.
- Afirmaciones de haber resuelto un problema famoso sin prueba formal verificable.
