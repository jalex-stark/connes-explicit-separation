import Connes.Phase3Obstruction.CapeTransfer
import Deprecated.Connes.Phase3Obstruction.CapeCut

/-! Declarations formerly in `Connes.Phase3Obstruction.CapeTransfer` that no main theorem uses. -/

/-! Share the remaining allowance after a recut. In the scaled
inequality multiply energy by w² and the unused reserve by f². -/
namespace MIPStar.Connes.Phase3Obstruction.Cape
open AltPort Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
variable {d n j q w f m : ℕ} {B : Base d} {X Q : CMatrix d} {a c r s y : ℝ}

def massCount (m : ℕ) := m*(100-m)-1

theorem massScale (hm : 1 ≤ m) (hu : m ≤ 50) :
    1/100 ≤ (m:ℝ)/100 ∧ (m:ℝ)/100 ≤ 1/2 ∧
    0 < mass (m/100) ∧ ((massCount m):ℝ) = 10000*mass (m/100) := by
  have e : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have u : (m:ℝ) ≤ 50 := by exact_mod_cast hu
  refine ⟨by linarith, by linarith, ?_,?_⟩
  · unfold mass
    nlinarith only [e,u]
  · have v : 1 ≤ m*(100-m) := Nat.mul_pos hm (by omega)
    unfold massCount mass
    rw [Nat.cast_sub v,Nat.cast_mul,Nat.cast_sub (by omega : m ≤ 100)]
    push_cast
    ring

variable [NeZero d]

theorem transfer (b : Brisk.Saved B n j q a y X)
    (hx : 0 ≤ X) (hc : 0 < mass c) (hq : 1 ≤ q) (hw : q ≤ w) (hf : 1 ≤ f)
    (ht : c * (q:ℝ)^2 ≤ mass c * w^2) (hz : 501/1000*r*s ≤ mass c*(f*y)^2)
    (he : mass c * (cost B.G Q * w^2 + Brisk.reserve B n j Q * f^2) ≤
      501/1000*r*s*w^2 + c*Brisk.reserve B n j X*f^2) :
    ∃ u, Brisk.Saved B n j w a u Q ∧ Real.sqrt (cost B.G Q) ≤ f*u := by
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let u := Real.sqrt (cost B.G Q) / f
  have id : (f:ℝ)*u = Real.sqrt (cost B.G Q) := mul_div_cancel₀ _ hf'.ne'
  refine ⟨u,⟨div_nonneg (Real.sqrt_nonneg _) hf'.le,?_⟩,id.symm.le⟩
  apply rebalance b.cap (Brisk.reservePos B n j hx) (Nat.cast_nonneg _) ht hq'
    (Nat.cast_le.mpr hw) hf' hc
  rw [id,Real.sq_sqrt (cost_pos _ _)]
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) _)

#print axioms transfer
end MIPStar.Connes.Phase3Obstruction.Cape
