import Foundation.FirstOrder.Incompleteness.Second
import Foundation.FirstOrder.Incompleteness.Definability

/-!
# Teorías de la Escalera con definición formal

Las definiciones vienen de la biblioteca Foundation (FormalizedFormalLogic). El nombre de
cada abreviatura coincide con el id de `data/sistemas/` (con `_` en lugar de `-`).
Solo los mantenedores añaden teorías aquí.
-/

namespace Escalera
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Aritmética de Robinson (`data/sistemas/q.json`). -/
abbrev q : ArithmeticTheory := RobinsonQ

/-- IΣ₁ (`data/sistemas/is1.json`). -/
abbrev is1 : ArithmeticTheory := ISigma 1

/-- Aritmética de Peano (`data/sistemas/pa.json`). -/
abbrev pa : ArithmeticTheory := Peano

end Escalera
