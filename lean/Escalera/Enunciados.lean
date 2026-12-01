import Escalera.Teorias

/-!
# Enunciados oficiales

Cada relación de `data/relaciones/` entre teorías ya formalizadas tiene aquí su enunciado,
con el id de la relación (cambiando `-` por `_`). Una prueba en
`Escalera/Pruebas/<id>.lean` debe demostrar exactamente ese enunciado, con el teorema
`Escalera.Pruebas.<id>.prueba` y sin más axiomas que `propext`, `Classical.choice` y
`Quot.sound`. Si lo consigue, la relación pasa a verificada sin intervención humana.

Solo los mantenedores añaden o cambian enunciados: son la definición de qué cuenta como
correcto.
-/

namespace Escalera
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- `A ⊇ B`: todo teorema de `B` es teorema de `A`. -/
def Extiende (A B : ArithmeticTheory) : Prop := B ⪯ A

/-- `A ⊢ Con(B)`, con la sentencia de consistencia estándar de Foundation. -/
def DemuestraCon (A B : ArithmeticTheory) [B.Δ₁] : Prop :=
  A ⊢ (B.consistent : ArithmeticSentence)

namespace Enunciados

/-- `r-is1-q`: IΣ₁ ⊇ Q. -/
def r_is1_q : Prop := Extiende is1 q

/-- `r-pa-is1-ext`: PA ⊇ IΣ₁. -/
def r_pa_is1_ext : Prop := Extiende pa is1

/-- `r-pa-is1`: PA ⊢ Con(IΣ₁). -/
def r_pa_is1 : Prop := DemuestraCon pa is1

end Enunciados
end Escalera
