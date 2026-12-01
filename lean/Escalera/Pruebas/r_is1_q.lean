import Escalera

namespace Escalera.Pruebas.r_is1_q
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- IΣ₁ ⊇ Q: Q ⪯ PA⁻ y PA⁻ ⪯ IΣ₁, ambos ya en Foundation. -/
theorem prueba : Enunciados.r_is1_q := by
  have h₁ : (RobinsonQ : ArithmeticTheory) ⪯ (PeanoMinus : ArithmeticTheory) := inferInstance
  have h₂ : (PeanoMinus : ArithmeticTheory) ⪯ (ISigma 1 : ArithmeticTheory) := inferInstance
  exact Entailment.WeakerThan.trans h₁ h₂

end Escalera.Pruebas.r_is1_q
