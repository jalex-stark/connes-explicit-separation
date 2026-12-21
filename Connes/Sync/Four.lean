import Connes.FiniteSpec

/-! Synchronous four-answer games on the disjoint union of both question sets. -/
namespace MIPStar.Connes.Sync

open Square
variable {n m : ℕ} (c : Board n m)

abbrev Q (n m : ℕ) := Fin n ⊕ Fin m

def test4 : Q n m → Q n m → I → I → Bool
  | .inl x, .inr y, i, j => c.check x y i j
  | _, _, _, _ => true

end MIPStar.Connes.Sync
