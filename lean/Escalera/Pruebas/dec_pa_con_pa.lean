import Escalera

namespace Escalera.Pruebas.dec_pa_con_pa
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Segundo teorema de incompletitud (Foundation): la teoría no demuestra su consistencia y,
por ser Σ₁-correcta, tampoco la refuta. -/
theorem prueba : Decisiones.dec_pa_con_pa := by
  unfold Decisiones.dec_pa_con_pa Independiente Referencia.con_pa
  exact ⟨consistent_unprovable pa, inconsistent_unprovable pa⟩

end Escalera.Pruebas.dec_pa_con_pa
