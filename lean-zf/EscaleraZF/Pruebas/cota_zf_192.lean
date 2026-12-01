import EscaleraZF
import ZF192.Solution

namespace EscaleraZF.Pruebas.cota_zf_192
open EscaleraZF

/-- N_ZF ≤ 192 con la máquina ZF192: es la prueba en Lean de James Chang, instanciada en el
enunciado oficial. -/
theorem prueba : Cotas.cota_zf_192 := by
  unfold Cotas.cota_zf_192 CotaZF
  refine ⟨rfl, PalomarZF192.nonhalting_of_consistent, ?_⟩
  exact PalomarZF192.exact192Claim

end EscaleraZF.Pruebas.cota_zf_192
