import Connes.TritShadow
import Connes.FiniteGrouping

/-! TRIT §5. The commuting strategy first measures an ordinary four-way
row or column and then reports the designated part of its outcome. -/
namespace MIPStar.Connes.Trit

open Square
open Win hiding K size
noncomputable section

variable {n m : ℕ} (c : Board n m)

def packA : A n m → I → J
  | (.inl x,p) => answer (key c x) p
  | (.inr y,p) => shade (c.col y) p

variable {G : Type} [Group G] (z : Fin m → K → G) (v : Fin n → I → G)

def potential : A n m → I → G
  | (.inl x,_) => rowPot (c.row x) (v x)
  | (.inr y,_) => boxPot (c.color y) (z y)

def scale : A n m → ℤ
  | (.inl x,_) => Win.size ((c.row x).getD 1)
  | (.inr _,_) => 2

def view : A n m → I → I → ℤ
  | (.inl x,_) => Win.alice ((c.row x).getD 1)
  | (.inr y,_) => Win.bob (c.col y) (c.color y)

theorem view_complete (q : A n m) : Complete (view c q) (scale c q) := by
  rcases q with ⟨x|y,p⟩
  · exact alice_complete ((c.row x).getD 1)
  · exact bob_complete (c.col y) (c.color y)

end
end MIPStar.Connes.Trit
