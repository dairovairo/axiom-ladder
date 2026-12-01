-- Archivo generado por tools/lean_cotas.py a partir de data/decisiones/. No lo edites a mano.
import Escalera.Referencia

namespace Escalera.Decisiones
open Escalera

/-- `data/decisiones/is1-con-is1.json`: is1 independiente «Consistencia de IΣ₁». -/
def dec_is1_con_is1 : Prop := Independiente is1 Referencia.con_is1

/-- `data/decisiones/pa-con-is1.json`: pa demuestra «Consistencia de IΣ₁». -/
def dec_pa_con_is1 : Prop := Demuestra pa Referencia.con_is1

/-- `data/decisiones/pa-con-pa.json`: pa independiente «Consistencia de PA». -/
def dec_pa_con_pa : Prop := Independiente pa Referencia.con_pa

end Escalera.Decisiones
