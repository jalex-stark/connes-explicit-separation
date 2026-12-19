import Connes.EchoLatent

/-! ECHO §8. Put both the left and the right versions of the
physical pin and trit origin on the same vector. -/
namespace MIPStar.Connes.Echo
open Square Trit Wire Clip
open Win hiding K size
noncomputable section
variable {n m w l : ℕ} (c : Board n m) (p : Plan n w)
    (o : Fin l → Origin n m w)
    {G : Type} [Group G] (z : Fin m → K → G) (v : Fin n → I → G) {j : G}

abbrev Both (l w : ℕ) := Fin l ⊕ Fin w

def pot : Both l w → I → G
  | .inl x => potential c z v ((o x).left,0)
  | .inr y => boxPot (p.rep y).2 (edgeValue c v (p.rep y).1 (p.rep y).2)

def den : Both l w → ℤ
  | .inl x => Trit.scale c ((o x).left,0)
  | .inr _ => 2

def vec : Both l w → I → I → ℤ
  | .inl x => view c ((o x).left,0)
  | .inr y => Win.bob (some (p.rep y).2) (p.rep y).2

theorem all (u : Both l w) : Complete (vec c p o u) (den c o u) := by
  rcases u with x | y
  · exact view_complete c ((o x).left,0)
  · exact bob_complete _ _

attribute [local irreducible] effect in
def twin (hj : j ≠ 1) : CoStrategy (Both l w) (Both l w) I I (H G) where
  ψ := state j
  norm_ψ := state_norm j hj
  alice x i := effect .L (pot c p o z v x) (den c o x) (vec c p o x i)
  bob y i := effect .R (pot c p o z v y) (den c o y) (vec c p o y i)
  alice_pos x _ := effect_pos .L _ (all c p o x).pos _
  bob_pos y _ := effect_pos .R _ (all c p o y).pos _
  alice_sum x := effect_sum .L _ (all c p o x)
  bob_sum y := effect_sum .R _ (all c p o y)
  comm _ _ _ _ := Win.commute _ _ _ _ _ _

attribute [local irreducible] effect in
theorem twin_agrees (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) :
    Sync.Copies (twin c p o z v hj) := by
  rintro (x|y) a b h
  · exact Sync.copies c z v hj hc (o x).left a b h
  · exact copy_zero hc _ _ _ a b h

#print axioms twin_agrees
end
end MIPStar.Connes.Echo
