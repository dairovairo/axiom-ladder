import I3_334Support.Logic.Target
import I3_334Support.Machine.Simulation

/-!
# Enunciado oficial de las cotas de N para ZFC + I3

La teoría ZFC + I3 (ZF, elección y la sentencia de un embedding elemental no trivial
`j : V_λ → V_λ`), su cálculo de deducción, la evaluación en modelos y la máquina sobre cinta
binaria vienen de James Chang (licencia MIT): son las definiciones de su enunciado autónomo
`I3_334.Challenge`, tomadas de los módulos `I3_334Support.Logic.*` y
`I3_334Support.Machine.*` que usa su prueba.

Aquí se generaliza su parte dependiente de la máquina. Cada transición se codifica como
`4 * siguiente + 2 * escribe + derecha` (derecha = 1); el estado `n` es la parada.
`CotaI3 tabla empaquetada n` certifica `N_{ZFC+I3} ≤ n`.
-/

namespace EscaleraI3
open PalomarI3380 (HaltsFrom blank Machine)
open PalomarI3380.Logic

namespace Internal
open PalomarI3380.Logic.Internal

variable (literal : Array Nat) (n : Nat) {V : Type} (E : V → V → Prop)

def LiteralStep (s t : Configuration V) : Prop :=
  ∃ q : Fin n, Numeral E q.val s.state ∧ ∃ read : Bool,
    let row := literal[2 * q.val + (if read then 1 else 0)]?.getD 0
    Move E read (row / 2 % 2 == 1) (row % 2 == 1) (row / 4) s t

/-- Dentro del modelo `E` (también no estándar), la máquina para desde la cinta en blanco. -/
def Halts : Prop :=
  ∃ len domain history zero start finish,
    NatObject E len ∧ Succ E len domain ∧ FunctionOn E history domain ∧ Empty E zero ∧
      ConfigurationCode E ⟨zero, zero, zero⟩ start ∧ At E history zero start ∧
      At E history len finish ∧
      (∃ final, ConfigurationCode E final finish ∧ Numeral E n final.state) ∧
      ∀ i, E i len → ∃ next s t before after, Succ E i next ∧
        At E history i before ∧ At E history next after ∧
        ConfigurationCode E s before ∧ ConfigurationCode E t after ∧ LiteralStep literal n E s t

end Internal

/-- `H` dice "la máquina para" en todo modelo de ZFC + I3. -/
def RepresentsHalting (literal : Array Nat) (n : Nat) (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → ZFCI3Model E →
    ∀ env : Nat → V, eval E H env ↔ Internal.Halts literal n E

/-- **Enunciado oficial de una cota de N para ZFC + I3.** La tabla tiene `n` estados y la
versión empaquetada coincide con ella fila a fila; si ZFC + I3 es consistente, la máquina no
para y la teoría no demuestra que no para; si es Σ₁-correcta, no decide su parada. -/
def CotaI3 (literal : Array Nat) (packed : Nat) (n : Nat) : Prop :=
  literal.size = 2 * n ∧
  (literal.toList.zipIdx.all fun (row, i) => (⟨n, packed⟩ : Machine).row (i / 2) (i % 2) == row) = true ∧
  (literal.toList.all fun row => row / 4 ≤ n) = true ∧
  ∃ H : Formula, RepresentsHalting literal n H ∧
    (ZFCI3Consistent → ¬ HaltsFrom ⟨n, packed⟩ blank ∧ ¬ ZFCI3Provable (Neg H)) ∧
    (ArithmeticSigma1Sound → ¬ ZFCI3Provable H ∧ ¬ ZFCI3Provable (Neg H))

end EscaleraI3
