import Connes.Phase3Obstruction.AtlasWalk

/-! Lift the two slides to an actual ordered pair as in ModelTransfer.
The price of replacing the nominal letter is independent of the two
commutation tolerances. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

variable {r l m z : UnitaryMatrix d} {μ δ ε : ℝ}
open Model (powerChange conjugateMul)

def Replica (D : CMatrix d) (x y : UnitaryMatrix d) (a b v h o μ δ : ℝ) : Prop :=
  ∃ r l m, Section D l m a b v h o ∧ disp r D ≤ μ ∧ WeightedNear D δ x (ad r l) ∧ y = ad r m

theorem changeSection (u : disp x D ≤ μ) (v : disp y D ≤ μ)
    (h : WeightedNear D (δ) x (ad r l)) (w : y = ad r m) (i j k : F) :
    WeightedNear D (54*δ+540*μ) (section19 x y i j k) (ad r (section19 l m i j k)) := by
  have c : disp (ck x y) D ≤ 4*μ := (disp_ck _ _ _).trans (by linarith only [u,v])
  have g : WeightedNear D (2*δ+10*μ) (ck x y) (ck (ad r l) y) :=
    (Accel.comm_pair h (WeightedNear.refl D y)).mono (by linarith only [u,v])
  have p := ((powerChange h u i).right (y^j.val)).mul (powerChange g c k)
  simp only [section19,conjugateMul,ad_pow,ad_ck,←w]
  exact p.mono (by linarith only [disp_digit v j,disp_digit c k])

theorem transfer (u : disp x D ≤ μ) (v : disp y D ≤ μ)
    (h : WeightedNear D (δ) x (ad r l)) (w : y = ad r m) (lr : disp r D ≤ μ)
    {s t : UnitaryMatrix d} {i j k i' j' k' : F}
    (z : disp s D ≤ 18*μ) (e : WeightedNear D (18*(δ+2*μ)) s (ad r t))
    (p : WeightedNear D ε (section19 l m i j k*t) (section19 l m i' j' k')) :
    WeightedNear D (ε+126*δ+1154*μ) (section19 x y i j k*s) (section19 x y i' j' k') := by
  have c := changeSection u v h w
  have g := (c i j k).mul e
  rw [←conjugateMul] at g
  have m := (p.left r).right r⁻¹
  rw [disp_inv] at m
  exact ((g.trans m).trans (c i' j' k').symm).mono (by linarith only [z,lr])

namespace Section
variable (p : Section D x y a b v h o)
include p

end Section

end
end MIPStar.Connes.Phase3Obstruction.Atlas
