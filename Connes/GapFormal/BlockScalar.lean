import Connes.GapFormal.RampNorm

/-! costscaleprice.tex, joint cost at t=74/5. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

open Real

/-- Combine the discarded cost and the two within-point bounds linearly (sec:scaleprice). -/
lemma linear_combined {A D U : ℝ} (a : A ≤ 2*D)
    (l : 2*U ≤ 2*D-(1-1/t)*A) :
    ce*(A/t) + cv*U ≤ combined*D := by
  have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr Bill.joint)
  have f := mul_le_mul_of_nonneg_left l cv_pos.le
  simp only [Bill.combined,t] at e f ⊢
  linarith only [e,f]

/-- Bound the energy after shifting the point means (sec:scaleprice). -/
lemma energy_cap {A B D V : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (a : A ≤ 2*D)
    (l : √V ≤ √(A/t)+B) :
    V ≤ A/t + 2*√(2/t)*√D*B+B^2 := by
  have r : 0 < t := by norm_num [t]
  have g : √(A/t) ≤ √(2/t)*√D := by
    rw [← sqrt_mul (by positivity),div_mul_eq_mul_div]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right a r.le)
  refine (sqrt_le_iff.mp l).2.trans ?_
  rw [add_sq,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right g q]

/-- Collect the weighted energy and variance with their common motion error (sec:scaleprice). -/
lemma joint_scalar {A B D U V W : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (a : A ≤ 2*D)
    (l : √V ≤ √(A/t)+B) (s : W ≤ B^2)
    (r : 2*U ≤ 2*D-(1-1/t)*A) :
    ce*V + cv*(U+W) ≤ combined*D + 2*ce*√(2/t)*√D*B + (ce+cv)*B^2 := by
  have m := mul_le_mul_of_nonneg_left (energy_cap p q a l) ce_pos.le
  have n := mul_le_mul_of_nonneg_left s cv_pos.le
  linarith only [linear_combined a r,m,n]

#print axioms joint_scalar
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
