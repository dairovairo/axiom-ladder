import Escalera

namespace Escalera.Pruebas.r_pa_is1_ext
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- PA ⊇ IΣ₁: instancia de Foundation. -/
theorem prueba : Enunciados.r_pa_is1_ext := by
  have h : (ISigma 1 : ArithmeticTheory) ⪯ (Peano : ArithmeticTheory) := inferInstance
  exact h

end Escalera.Pruebas.r_pa_is1_ext
