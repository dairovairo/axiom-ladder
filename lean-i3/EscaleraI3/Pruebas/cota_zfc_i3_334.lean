import EscaleraI3
import I3_334.Solution
import I3_334.Machine.Bindings

namespace EscaleraI3.Pruebas.cota_zfc_i3_334
open EscaleraI3

/-- N_{ZFC+I3} ≤ 334 con la máquina I3-334: la prueba en Lean de James Chang, instanciada en
el enunciado oficial. -/
theorem prueba : Cotas.cota_zfc_i3_334 := by
  unfold Cotas.cota_zfc_i3_334 CotaI3
  exact ⟨PalomarI3334.literal_binding.2.1, PalomarI3334.literal_binding.2.2.1,
    PalomarI3334.literal_binding.2.2.2.1, PalomarI3334.exactClaim⟩

end EscaleraI3.Pruebas.cota_zfc_i3_334
