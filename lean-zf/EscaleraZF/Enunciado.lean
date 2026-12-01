import ZF192Support.Machine.BinaryTape
import ZF192Support.Palomar.Definitions.Statement

/-!
# Enunciado oficial de las cotas de N_ZF

La teoría ZF, su cálculo de deducción, sus axiomas (con los esquemas completos de separación
y reemplazo), la evaluación de fórmulas en modelos y la cinta binaria vienen de James Chang
(licencia MIT): son las mismas definiciones que su enunciado autónomo `ZF192.Challenge`
(que solo depende de la biblioteca estándar), tomadas de los módulos
`ZF192Support.Logic.Source.Definitions`, `ZF192Support.Palomar.Definitions.*` y
`ZF192Support.Machine.BinaryTape`, que son los que usa su prueba. Su herramienta de
comparación (`comparator.json`) comprueba que coinciden con el enunciado autónomo.

Aquí se generaliza su parte dependiente de la máquina a cualquier tabla: `InternalLinkedHalts`
dice, dentro de un modelo de ZF (también no estándar), que la máquina para desde la cinta en
blanco. `CotaZF tabla n` certifica `N_ZF ≤ n`: si ZF es consistente, la máquina no para y ZF no
puede demostrar la sentencia que dice que no para.
-/

namespace EscaleraZF
open PalomarZF192Arithmetic PalomarZF192Theory

abbrev Row := Option (Bool × Bool × Nat)

/-- Tabla de una máquina: para cada estado `q` (desde 0), la transición al leer 0 y al leer 1:
`some (escribe, derecha, siguiente)`. El estado `n` (uno más que el último) es la parada. -/
abbrev Tabla := List (Row × Row)

section InternalSets
variable (rows : Tabla) (n : Nat) {V : Type} (E : V → V → Prop)

def Step (s t : Conf V) : Prop :=
 Valid E s ∧ Valid E t ∧ ∃ q : Fin n, Numeral E q.val s.q ∧
 ∃ read write direction next,
 (if read then (rows.getD q.val (none,none)).2 else (rows.getD q.val (none,none)).1) = some (write,direction,next) ∧
 Move E read write direction next s t

def Terminal (s : Conf V) : Prop := ∀ q : Fin n, ¬ Numeral E q.val s.q

def NumericStep (before after : V) : Prop :=
 ∃ s t : Conf V, NumericConfCode E s before ∧ NumericConfCode E t after ∧ Step rows n E s t

def RunEdge (initial next tail : V) : Prop :=
 (Empty E tail ∧ next = initial) ∨
 (¬ Empty E tail ∧ ∃ previous, ListHead E tail previous ∧ NumericStep rows n E previous next)

def LinkedRun (initial code : V) : Prop :=
 NatObject E initial ∧ NatObject E code ∧ ¬ Empty E code ∧
 ∃ zero domain f, Empty E zero ∧ Succ E code domain ∧ FunctionOn E f domain ∧
 At E f zero code ∧ At E f code zero ∧
 (∀ i x, E i domain → At E f i x → NatObject E x) ∧
 ∀ i, E i code → ∃ j x y, Succ E i j ∧ At E f i x ∧ At E f j y ∧
 ListTail E x y ∧ (Empty E x ∨ ∃ a b, ListHead E x a ∧ ListTail E x b ∧ RunEdge rows n E initial a b)

/-- Dentro del modelo `E` de ZF, la máquina para desde la cinta en blanco. -/
def InternalLinkedHalts : Prop :=
 ∃ zero hist last, ∃ (t : Conf V), Empty E zero ∧ LinkedRun rows n E zero hist ∧
 ListHead E hist last ∧ NumericConfCode E t last ∧ Valid E t ∧ Terminal n E t

end InternalSets

/-- La máquina como función de transición sobre cinta binaria. -/
def maquina (rows : Tabla) : BinaryTape.TMN := fun q read =>
  let r := rows.getD q (none, none)
  if read then r.2 else r.1

/-- `H` dice "la máquina para" en todo modelo de ZF, incluidos los no estándar. -/
def Representa (rows : Tabla) (n : Nat) (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
  ∀ s : Nat → V, eval E H s ↔ InternalLinkedHalts rows n E

/-- **Enunciado oficial de una cota de N_ZF.** La tabla tiene `n` estados; si ZF es
consistente, la máquina no para desde la cinta en blanco y ZF no demuestra la sentencia que
dice que no para; y si ZF es Σ₁-correcta, no demuestra ni eso ni lo contrario. -/
def CotaZF (rows : Tabla) (n : Nat) : Prop :=
  rows.length = n ∧
  (Consistent → ¬ BinaryTape.Halts (maquina rows) (BinaryTape.zc 0 [] [])) ∧
  ∃ H : Formula, Representa rows n H ∧ (Consistent → ¬ Provable (Neg H)) ∧
    (ArithmeticSigma1Sound → (¬ Provable H) ∧ (¬ Provable (Neg H)))

end EscaleraZF
