import Connes.GapFormal.BlendView
import Connes.GapFormal.ViewSquare

/-! Dinur/paper/costweighted.tex eq:bothC. The two advertised
bounds on the opposite variance, before discarding either credit. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

variable (R J : View F ι)

/-- Bound the squared difference of agreements by the mean discrepancy (eq:bothC). -/
lemma dif_bound (h : Valid S R) (g : Valid S J) :
    (valueOp S R - valueOp S J)^2 ≤ mix (Pts).w (gap R J) := by
  have he : valueOp S (dif R J) = valueOp S R - valueOp S J := by
    simp only [valueOp,dif,Matrix.mul_sub,sum_sub_distrib,m_sub]
  rw [← he]
  apply view_square S (dif R J)
  · intro z a; rw [dif,conjTranspose_sub,h.herm,g.herm]
  · intro z a x w c
    exact (h.remote z a x w c).sub_left (g.remote z a x w c)

/-- Rewrite the discrepancy term using agreement with the mixture (eq:bothC). -/
lemma dif_scale :
    (Fee.m/(1-Fee.m)) • (valueOp S R - valueOp S (blend R J))^2 =
    (Fee.m*(1-Fee.m)) • (valueOp S R - valueOp S J)^2 := by
  have e : valueOp S R - valueOp S (blend R J) =
      (1-Fee.m) • (valueOp S R - valueOp S J) := by
    rw [value_mix]
    module
  rw [e,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,pow_two]
  norm_num [Fee.m]

/-- Bound the mixed variance from both sides while retaining the primary variance (eq:bothC). -/
theorem bothC (h : Valid S R) (g : Valid S J) :
    Fee.m • variance R + (Fee.m/(1-Fee.m)) •
      (valueOp S R - valueOp S (blend R J))^2 ≤ variance (blend R J) ∧
    variance (blend R J) ≤ 1 - (valueOp S (blend R J))^2 := by
  constructor
  · rw [dif_scale,var_mix]
    have hm := sub_nonneg.mpr Fee.m_lt.le
    exact add_le_add (le_add_of_nonneg_right (smul_nonneg hm g.var_pos))
      (smul_le_smul_of_nonneg_left (dif_bound S R J h g) (mul_nonneg Fee.m_pos.le hm))
  · have v := blend_valid S R J h g
    exact sub_le_sub le_rfl (view_square S _ v.herm v.remote)

#print axioms bothC
end Channel
end MIPStar.GapFormal.ScalePrice
