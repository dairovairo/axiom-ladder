import Escalera.Teorias

/-!
# Enunciados de referencia y veredictos

Enunciados famosos escritos en Lean (los de `data/enunciados/` con campo `lean`) y los tres
veredictos posibles de una teoría sobre un enunciado. Los enunciados oficiales de cada
veredicto concreto se generan en `Escalera/Decisiones.lean`. Solo los mantenedores añaden
enunciados aquí: decidir qué fórmula representa un enunciado famoso es la parte delicada.
-/

namespace Escalera
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `T` demuestra `φ`. -/
def Demuestra (T : ArithmeticTheory) (φ : ArithmeticSentence) : Prop := T ⊢ φ

/-- `T` demuestra la negación de `φ`. -/
def Refuta (T : ArithmeticTheory) (φ : ArithmeticSentence) : Prop := T ⊢ ∼φ

/-- `T` no demuestra ni `φ` ni su negación. -/
def Independiente (T : ArithmeticTheory) (φ : ArithmeticSentence) : Prop := T ⊬ φ ∧ T ⊬ ∼φ

namespace Referencia

/-- Consistencia de IΣ₁ (`data/enunciados/con-is1.json`). -/
noncomputable def con_is1 : ArithmeticSentence := (is1.consistent : ArithmeticSentence)

/-- Consistencia de PA (`data/enunciados/con-pa.json`). -/
noncomputable def con_pa : ArithmeticSentence := (pa.consistent : ArithmeticSentence)

end Referencia
end Escalera
