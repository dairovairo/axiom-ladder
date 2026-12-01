import Escalera

namespace Escalera.Pruebas.dec_is1_con_is1
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Segundo teorema de incompletitud (Foundation): la teoría no demuestra su consistencia y,
por ser Σ₁-correcta, tampoco la refuta. -/
theorem prueba : Decisiones.dec_is1_con_is1 := by
  unfold Decisiones.dec_is1_con_is1 Independiente Referencia.con_is1
  exact ⟨consistent_unprovable is1, inconsistent_unprovable is1⟩

end Escalera.Pruebas.dec_is1_con_is1
