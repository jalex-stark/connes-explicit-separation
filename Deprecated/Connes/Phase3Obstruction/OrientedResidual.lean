import Connes.Phase3Obstruction.OrientedResidual
import Deprecated.Connes.Phase3Obstruction.AngleMean

/-! Declarations formerly in `Connes.Phase3Obstruction.OrientedResidual` that no main theorem uses. -/

/-! The squared residual uses both orientations. A translation in the
central coordinate ensures their squared means agree. -/
namespace MIPStar.Connes.Phase3Obstruction.Oriented
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Central (Linked linked_cube linked_avg)
open Accel (mean_root mean_pos)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

variable (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
include p hx

theorem bothSq (i j k : F) :
    let f := lift19 a b X
    let R := f - P f + (f - Q f)
    hsNorm (lift19 a b (loss x X + loss y X) i j k - R i j k)^2 ≤
      4/3*δ^2*pairPrice c j k + 4*δ^2*avg (fun n => t k n^2) := by
  let A := lift19 a b (cyclic x X) i j k - P (lift19 a b X) i j k
  let B := lift19 a b (cyclic y X) i j k - Q (lift19 a b X) i j k
  intro f R
  have h : lift19 a b (loss x X + loss y X) i j k - R i j k = -(A+B) := by
    simp only [A,B,R,f,Pi.add_apply,Pi.sub_apply,lift19,loss,map_add,map_sub]
    abel
  rw [h,hsNorm_neg]
  linarith only [xSq p hx i j k,ySq p hx i j k,sq_nonneg (hsNorm A-3*hsNorm B),
    pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le A B) 2]

end
end MIPStar.Connes.Phase3Obstruction.Oriented
