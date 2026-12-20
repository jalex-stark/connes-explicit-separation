import Connes.GapFormal.PrimaryView
import Connes.GapFormal.PricesJ

/-! Dinur/paper/costweighted.tex eq:bothC. Keep the full
mean-square discrepancy of the two remote views in the mixture. -/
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

/-- Mix the two remote views with the prescribed scalar weight (eq:bothC). -/
def blend : View F ι := fun x a => Fee.m • R x a + (1-Fee.m) • J x a
/-- Subtract the two views pointwise (eq:bothC). -/
def dif : View F ι := fun x a => R x a - J x a
/-- Sum of squared differences of the views at one point (eq:bothC). -/
def gap (x : Point F) := ∑ a, (dif R J x a)^2

/-- Expand the square of a mixture without assuming commutation (eq:bothC). -/
lemma expand_blend (X Y : Op ι) :
    (Fee.m • X + (1-Fee.m) • Y)^2 =
    Fee.m • X^2 + (1-Fee.m) • Y^2 - (Fee.m*(1-Fee.m)) • (X-Y)^2 := by
  simp only [pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul]
  module

omit [Nonempty F] in
/-- Expand the sum of squares of the mixed view (eq:bothC). -/
lemma blend_sum (x : Point F) :
    ∑ a, (blend R J x a)^2 =
    Fee.m • (∑ a, (R x a)^2) + (1-Fee.m) • (∑ a, (J x a)^2) -
      (Fee.m*(1-Fee.m)) • gap R J x := by
  simp only [blend,expand_blend,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,dif,gap]

/-- The variance of the mixture retains the mean squared discrepancy (eq:bothC). -/
lemma var_mix :
    variance (blend R J) = Fee.m • variance R + (1-Fee.m) • variance J +
    (Fee.m*(1-Fee.m)) • mix (Pts).w (gap R J) := by
  simp only [variance,blend_sum,m_sub,m_add,m_scale]
  module

/-- Agreement depends linearly on the mixture (eq:bothC). -/
lemma value_mix :
    valueOp S (blend R J) = Fee.m • valueOp S R + (1-Fee.m) • valueOp S J := by
  simp only [valueOp,blend,Matrix.mul_add,Matrix.mul_smul,sum_add_distrib,
    ← Finset.smul_sum,m_add,m_scale]

omit [Nonempty F] in
/-- Remote commutation is preserved under real scaling (eq:bothC). -/
lemma side_scale {X : Op ι} (h : side S X) (a : ℝ) : side S (a • X) := by
  intro z w c
  unfold Commute SemiconjBy
  rw [Matrix.smul_mul,Matrix.mul_smul,(h z w c).eq]

omit [Nonempty F] in
/-- Mixing two valid views gives a valid view (eq:bothC). -/
lemma blend_valid (h : Valid S R) (g : Valid S J) : Valid S (blend R J) where
  herm z a := by simp only [blend,conjTranspose_add,conjTranspose_smul,h.herm,g.herm,star_trivial]
  remote z a x w c :=
    (side_scale S (h.remote z a) Fee.m x w c).add_left
      (side_scale S (g.remote z a) (1-Fee.m) x w c)
  bound z := by
    rw [blend_sum]
    have e : 0 ≤ gap R J z := by
      refine sum_nonneg fun a _ => Channel.sq_pos ?_
      rw [dif,conjTranspose_sub,h.herm,g.herm]
    have h₁ := Fee.m_pos.le
    have h₂ := sub_nonneg.mpr Fee.m_lt.le
    refine (sub_le_self _ (smul_nonneg (mul_nonneg h₁ h₂) e)).trans ?_
    refine (add_le_add (smul_le_smul_of_nonneg_left (h.bound z) h₁)
      (smul_le_smul_of_nonneg_left (g.bound z) h₂)).trans_eq ?_
    rw [← add_smul,add_sub_cancel,one_smul]

#print axioms var_mix
#print axioms value_mix
#print axioms blend_valid
end Channel
end MIPStar.GapFormal.ScalePrice
