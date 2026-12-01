import Escalera.Teorias
import Foundation.FirstOrder.Incompleteness.Halting

/-!
# Máquinas de Turing y el enunciado oficial de las cotas de N_T

Una máquina tiene una cinta infinita en los dos sentidos, alfabeto `{0, 1}` y empieza en el
estado 1 con la cinta en blanco. `N_T` es el menor número de estados de una máquina que no
para y cuya no-detención `T` no puede demostrar. Una cota `N_T ≤ n` se certifica con una
máquina `M` de `n` estados y una prueba de `CotaNT T M`.

La fórmula aritmética de "`M` para" es la que da Foundation (`codeOfREPred`) para el
predicado computable `Para`; `formulaPara_spec` demuestra que dice exactamente eso en ℕ.
-/

namespace Escalera
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Una máquina: lista de transiciones `(escribe, mueve, siguiente)`. La del estado `q`
(numerado desde 1) leyendo `b` está en la posición `2 * (q - 1) + b`. `mueve = 1` es a la
derecha, cualquier otro valor a la izquierda; `siguiente = 0` es parar. -/
abbrev Maquina := List (ℕ × ℕ × ℕ)

/-- Configuración `(estado, izquierda, derecha)`. La celda bajo el cabezal es el bit bajo de
`derecha`; los demás bits de cada número son las celdas cada vez más lejanas. -/
abbrev Config := ℕ × ℕ × ℕ

/-- Un paso de cálculo. En el estado 0 (parada) la configuración ya no cambia. -/
def paso (M : Maquina) (c : Config) : Config :=
  if c.1 = 0 then c else
    if (M.getD (2 * (c.1 - 1) + c.2.2 % 2) (0, 0, 0)).2.1 = 1 then
      ((M.getD (2 * (c.1 - 1) + c.2.2 % 2) (0, 0, 0)).2.2,
        c.2.1 * 2 + (M.getD (2 * (c.1 - 1) + c.2.2 % 2) (0, 0, 0)).1 % 2,
        c.2.2 / 2)
    else
      ((M.getD (2 * (c.1 - 1) + c.2.2 % 2) (0, 0, 0)).2.2,
        c.2.1 / 2,
        (c.2.2 / 2 * 2 + (M.getD (2 * (c.1 - 1) + c.2.2 % 2) (0, 0, 0)).1 % 2) * 2 + c.2.1 % 2)

/-- La configuración tras `k` pasos desde el estado 1 con la cinta en blanco. -/
def config (M : Maquina) (k : ℕ) : Config := (paso M)^[k] (1, 0, 0)

/-- `M` ha parado tras `k` pasos. -/
def ParaEn (M : Maquina) (k : ℕ) : Prop := (config M k).1 = 0

instance (M : Maquina) (k : ℕ) : Decidable (ParaEn M k) :=
  inferInstanceAs (Decidable ((config M k).1 = 0))

/-- `M` para alguna vez. -/
def Para (M : Maquina) : Prop := ∃ k, ParaEn M k

lemma paso_primrec : Primrec₂ paso := by
  unfold paso
  primrec

lemma config_primrec : Primrec₂ config := by
  unfold config
  exact Primrec.nat_iterate Primrec.snd (Primrec.const _)
    (paso_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

lemma paraEn_primrec : PrimrecRel ParaEn := by
  refine PrimrecRel.mk ?_
  unfold ParaEn
  exact Primrec.eq.comp (Primrec.fst.comp config_primrec) (Primrec.const 0)

/-- Que una máquina pare es recursivamente enumerable. -/
lemma para_re : REPred Para := by
  have hf : Partrec fun M : Maquina ↦ Nat.rfind fun k ↦ (Part.some (decide (ParaEn M k))) :=
    Partrec.rfind (paraEn_primrec.decide.to_comp.partrec₂)
  refine (Partrec.dom_re hf).of_eq ?_
  intro M
  constructor
  · intro h
    obtain ⟨k, hk, -⟩ := Nat.rfind_dom.mp h
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩
    exact Nat.rfind_dom.mpr ⟨k, by simpa using hk, fun _ ↦ trivial⟩

/-- El predicado sobre números: `n` codifica una máquina que para. -/
def ParaCodigo (n : ℕ) : Prop := (Encodable.decode (α := Maquina) n).elim False Para

lemma paraCodigo_re : REPred ParaCodigo := REPred.iff_decoded_pred.mp para_re

/-- La fórmula aritmética oficial de "la máquina de código `x` para". -/
noncomputable def formulaPara : ArithmeticSemisentence 1 := codeOfREPred ParaCodigo

/-- En los números naturales, la fórmula dice exactamente que la máquina para. -/
theorem formulaPara_spec (M : Maquina) :
    formulaPara.Evalb ![Encodable.encode M] ↔ Para M := by
  rw [formulaPara, codeOfREPred_spec paraCodigo_re]
  simp [ParaCodigo]

/-- **Enunciado oficial de una cota.** `M` no para, y `T` no puede demostrar que no para.
Si `M` tiene `n` estados, esto certifica `N_T ≤ n`. -/
def CotaNT (T : ArithmeticTheory) (M : Maquina) : Prop :=
  ¬ Para M ∧ T ⊬ ∼(formulaPara/[Encodable.encode M])

/-- Comprobación de que el enunciado no es vacío: una máquina que para nunca da cota. -/
example : Para [(1, 1, 0), (1, 1, 0)] := ⟨1, rfl⟩

end Escalera
