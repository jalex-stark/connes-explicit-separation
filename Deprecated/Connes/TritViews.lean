import Connes.TritViews
import Deprecated.Connes.TritGame

/-! Declarations formerly in `Connes.TritViews` that no main theorem uses. -/

/-! TRIT §5. The commuting strategy first measures an ordinary four-way
row or column and then reports the designated part of its outcome. -/
namespace MIPStar.Connes.Trit

open Square
open Win hiding K size
noncomputable section

variable {n m : ℕ} (c : Board n m)

def origin : B m → Fin m
  | .inl (y,_) => y
  | .inr j => c.Y j

def packB : B m → I → K
  | .inl (_,u), b => if b = u then 0 else 1
  | .inr j, b => side (some j) b

variable {G : Type} [Group G] (z : Fin m → K → G) (v : Fin n → I → G)

/-- State in the signed regular representation, allowing a column on either side. -/
def raw (j : G) (hj : j ≠ 1) : CoStrategy (A n m) (B m) I I (H G) where
  ψ := state j
  norm_ψ := state_norm j hj
  alice x a := effect .L (potential c z v x) (scale c x) (view c x a)
  bob y b := effect .R (boxPot (c.color (origin c y)) (z (origin c y))) 2
    (bob (c.col (origin c y)) (c.color (origin c y)) b)
  alice_pos x a := effect_pos .L _ (view_complete c x).pos _
  bob_pos _ _ := effect_pos .R _ (by decide : (0 : ℤ) < 2) _
  alice_sum x := effect_sum .L _ (view_complete c x)
  bob_sum _ := effect_sum .R _ (bob_complete _ _)
  comm _ _ _ _ := commute _ _ _ _ _ _

end
end MIPStar.Connes.Trit
