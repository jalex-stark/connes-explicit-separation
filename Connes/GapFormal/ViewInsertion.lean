import Connes.GapFormal.BatchIdentity
import Connes.GapFormal.PricesJ

/-! Dinur/paper/costweighted.tex eq:bothC. Orthogonality and Jensen
for a family of remote coefficients, including their difference. -/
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

section
variable [DecidableEq ι] (P : Projectors A ι) (T : A → Op ι)

/-- Align each coefficient with its matching projector. -/
def aligned := ∑ a, P.E a * T a

/-- The aligned operator is Hermitian under the stated commutation conditions. -/
lemma aligned_star (h : ∀ a, (T a)ᴴ = T a) (k : ∀ a, Commute (T a) (P.E a)) :
    (aligned P T)ᴴ = aligned P T := by
  simp only [aligned,conjTranspose_sum,conjTranspose_mul,h,(HS.orth _ _).star,(k _).eq]

/-- Multiplying by an outcome selects its matching coefficient. -/
lemma aligned_left (x : A) : P.E x * aligned P T = P.E x * T x := by
  rw [aligned,Matrix.mul_sum,sum_eq_single x]
  · rw [← Matrix.mul_assoc,P.proj]
  · intro i _ e
    rw [← Matrix.mul_assoc,BridgePath.proj_orthogonal P x i (Ne.symm e),Matrix.zero_mul]
  · simp

/-- Bound the aligned square by the sum of all coefficient squares. -/
lemma aligned_cap (h : ∀ a, (T a)ᴴ = T a) (k : ∀ a, Commute (T a) (P.E a)) :
    (aligned P T)^2 ≤ ∑ a, (T a)^2 := by
  have e := aligned_star P T h k
  apply form_le (by rw [conjTranspose_pow,e])
    (by simp only [conjTranspose_sum,conjTranspose_pow,h])
  intro u
  rw [form_sq e,sum_mulVec,ip_sum_r,← Leakage.resolve P (aligned P T *ᵥ u)]
  refine sum_le_sum fun a _ => ?_
  rw [mulVec_mulVec,aligned_left,← mulVec_mulVec,form_sq (h a)]
  exact (HS.orth P a).contract _

variable [Nonempty F] (S : Scan F ι) (R : View F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Write the agreement as an average over individual lines. -/
lemma raw_value : valueOp S R = mix (Pts).w fun z =>
    mix (S.lines z).w fun w => aligned (S.P z w) (R z) := by
  simp only [valueOp,Scan.M,Leakage.avg,aligned,m_sum,m_right]

/-- Bound the agreement square by the mean sum of coefficient squares. -/
theorem view_square (h : ∀ z a, (R z a)ᴴ = R z a)
    (k : ∀ z a, side S (R z a)) :
    (valueOp S R)^2 ≤ mix (Pts).w fun z => ∑ a, (R z a)^2 := by
  have he (z w) := aligned_star (S.P z w) (R z) (h z) (fun a => k z a z w a)
  rw [raw_value]
  refine (m_jensen _ _ (fun z => m_herm (S.lines z) _ (he z))).trans ?_
  refine m_mono _ fun z => (m_jensen _ _ (he z)).trans ?_
  rw [← m_const (S.lines z) (∑ a, (R z a)^2)]
  exact m_mono _ fun w => aligned_cap _ _ (h z) (fun a => k z a z w a)

end

/-! Keep the full
mean-square discrepancy of the two remote views in the mixture. -/
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

section
variable (R J : View F ι)

section

/-- Mix the two remote views with the prescribed scalar weight. -/
def blend : View F ι := fun x a => Fee.m • R x a + (1-Fee.m) • J x a
/-- Subtract the two views pointwise. -/
def dif : View F ι := fun x a => R x a - J x a
/-- Sum of squared differences of the views at one point. -/
def gap (x : Point F) := ∑ a, (dif R J x a)^2

/-- Expand the square of a mixture without assuming commutation. -/
lemma expand_blend (X Y : Op ι) :
    (Fee.m • X + (1-Fee.m) • Y)^2 =
    Fee.m • X^2 + (1-Fee.m) • Y^2 - (Fee.m*(1-Fee.m)) • (X-Y)^2 := by
  simp only [pow_two,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul]
  module

omit [Nonempty F] in
/-- Expand the sum of squares of the mixed view. -/
lemma blend_sum (x : Point F) :
    ∑ a, (blend R J x a)^2 =
    Fee.m • (∑ a, (R x a)^2) + (1-Fee.m) • (∑ a, (J x a)^2) -
      (Fee.m*(1-Fee.m)) • gap R J x := by
  simp only [blend,expand_blend,sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,dif,gap]

/-- The variance of the mixture retains the mean squared discrepancy. -/
lemma var_mix :
    variance (blend R J) = Fee.m • variance R + (1-Fee.m) • variance J +
    (Fee.m*(1-Fee.m)) • mix (Pts).w (gap R J) := by
  simp only [variance,blend_sum,m_sub,m_add,m_scale]
  module

/-- Agreement depends linearly on the mixture. -/
lemma value_mix :
    valueOp S (blend R J) = Fee.m • valueOp S R + (1-Fee.m) • valueOp S J := by
  simp only [valueOp,blend,Matrix.mul_add,Matrix.mul_smul,sum_add_distrib,
    ← Finset.smul_sum,m_add,m_scale]

omit [Nonempty F] in
/-- Remote commutation is preserved under real scaling. -/
lemma side_scale {X : Op ι} (h : side S X) (a : ℝ) : side S (a • X) := by
  intro z w c
  unfold Commute SemiconjBy
  rw [Matrix.smul_mul,Matrix.mul_smul,(h z w c).eq]

omit [Nonempty F] in
/-- Mixing two valid views gives a valid view. -/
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

end

/-! The two advertised
bounds on the opposite variance, before discarding either credit. -/

/-- Bound the squared difference of agreements by the mean discrepancy. -/
lemma dif_bound (h : Valid S R) (g : Valid S J) :
    (valueOp S R - valueOp S J)^2 ≤ mix (Pts).w (gap R J) := by
  have he : valueOp S (dif R J) = valueOp S R - valueOp S J := by
    simp only [valueOp,dif,Matrix.mul_sub,sum_sub_distrib,m_sub]
  rw [← he]
  apply view_square S (dif R J)
  · intro z a; rw [dif,conjTranspose_sub,h.herm,g.herm]
  · intro z a x w c
    exact (h.remote z a x w c).sub_left (g.remote z a x w c)

/-- Rewrite the discrepancy term using agreement with the mixture. -/
lemma dif_scale :
    (Fee.m/(1-Fee.m)) • (valueOp S R - valueOp S (blend R J))^2 =
    (Fee.m*(1-Fee.m)) • (valueOp S R - valueOp S J)^2 := by
  have e : valueOp S R - valueOp S (blend R J) =
      (1-Fee.m) • (valueOp S R - valueOp S J) := by
    rw [value_mix]
    module
  rw [e,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,pow_two]
  norm_num [Fee.m]

/-- Bound the mixed variance from both sides while retaining the primary variance. -/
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

end

/-! Dinur/paper/costweighted.tex. The two channels on primary
operators. A conditional average in an insertion costs a positive square (sec:weighted). -/
section
variable (X : Op ι)

/-- Sandwich the input by the averaged point effects. -/
def L := mix (Pts).w fun z => ∑ a, (S.M z).E a * X * (S.M z).E a
/-- Average the pinching by the actual line projectors. -/
def D := mix (Pts).w fun z => mix (S.lines z).w fun w => HS.pinch (S.P z w) X

omit [DecidableEq ι] in
/-- A sandwich by the mean is bounded by the mean sandwich on positive inputs. -/
lemma mean_sandwich (p : Draw A) (T : A → Op ι) (h : ∀ a, (T a)ᴴ = T a) (g : 0 ≤ X) :
    mix p.w T * X * mix p.w T ≤ mix p.w (fun a => T a * X * T a) := by
  have e : 0 ≤ mix p.w (fun a => (T a - mix p.w T)*X*(T a - mix p.w T)) := by
    refine mix_nn p.pos _ fun a => self_nn g ?_
    rw [conjTranspose_sub,h,m_herm p T h]
  simp only [Matrix.sub_mul,Matrix.mul_sub,m_sub,m_left,m_right,m_const] at e
  exact sub_nonneg.mp (by convert e using 1; abel)

/-- Compare the mean measurement channel with the line pinching channel. -/
theorem compare_channels (h : 0 ≤ X) : L S X ≤ D S X := by
  unfold L D
  refine m_mono _ fun z => ?_
  simp only [HS.pinch,m_sum]
  exact sum_le_sum fun a _ => mean_sandwich X (S.lines z)
    (fun w => (S.P z w).E a) (fun w => (HS.orth _ _).star) h

/-- The mean measurement channel preserves order. -/
lemma L_mono {X Y : Op ι} (h : X ≤ Y) : L S X ≤ L S Y := by
  unfold L
  refine m_mono _ fun z => sum_le_sum fun a _ => ?_
  simpa only [mean_star] using HS.push_le h ((S.M z).E a)

/-- The line pinching channel preserves order. -/
lemma D_mono {X Y : Op ι} (h : X ≤ Y) : D S X ≤ D S Y := by
  unfold D
  exact m_mono _ fun z => m_mono _ fun w => HS.pinch_mono _ h

/-- The line pinching channel fixes the identity. -/
lemma D_one : D S 1 = 1 := by simp only [D,HS.pinch_one,m_const]

/-- The image of the identity records the primary variance. -/
lemma L_one : L S 1 = 1 - variance (primary S) := by
  simp only [L,variance,primary,Matrix.mul_one,pow_two,sub_sub_cancel]

/-- The mean measurement channel preserves positivity. -/
lemma L_pos (h : 0 ≤ X) : 0 ≤ L S X := by
  simpa [L,mix] using L_mono S h

/-- The line pinching channel preserves positivity. -/
lemma D_pos (h : 0 ≤ X) : 0 ≤ D S X :=
  (L_pos S X h).trans (compare_channels S X h)

end

/-! Dinur/paper/costweighted.tex, following eq:bothC. Complete a
square in all letter blocks. At the identity this retains the opposite
variance. At the mean it bounds the averaged channel from below. -/
variable (R : View F ι) (X B : Op ι)

/-- Primary operator commuting with every operator that commutes with the original primary
projections. -/
def Local (Y : Op ι) := ∀ Z, side S Z → Commute Y Z

/-- Expand one weighted square using commutation with the remote coefficient. -/
lemma one_block {H Z : Op ι} (hh : Hᴴ = H) (hz : Zᴴ = Z)
    (hc : Commute Z H) (hx : Commute X Z) :
    (H-Z*B)ᴴ*X*(H-Z*B) = H*X*H-H*Z*X*B-Bᴴ*X*(H*Z)+Bᴴ*X*Z^2*B := by
  have e : Z*X = X*Z := hx.symm.eq
  rw [conjTranspose_sub,conjTranspose_mul,hh,hz,pow_two]
  simp only [Matrix.sub_mul,Matrix.mul_sub]
  have h₁ : H*X*(Z*B) = H*Z*X*B := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc H X Z,hx.eq,← Matrix.mul_assoc]
  have h₂ : Bᴴ*Z*X*H = Bᴴ*X*(H*Z) := by
    rw [Matrix.mul_assoc Bᴴ Z X,e,← Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]
  have h₃ : Bᴴ*Z*X*(Z*B) = Bᴴ*X*(Z*Z)*B := by
    rw [Matrix.mul_assoc Bᴴ Z X,e]; simp only [Matrix.mul_assoc]
  rw [h₁,h₂,h₃]
  abel

variable (v : Valid S R) (h : Local S X) (hx : 0 ≤ X)
include v h hx

/-- Sum the positive squares over points and letters. -/
lemma sum_square :
    0 ≤ L S X - valueOp S R * X * B - Bᴴ * X * valueOp S R +
      Bᴴ * X * (1-variance R) * B := by
  have e : 0 ≤ mix (Pts).w (fun z => ∑ a,
      ((S.M z).E a-R z a*B)ᴴ*X*((S.M z).E a-R z a*B)) := by
    exact mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => sand_nn hx _
  have he (z a) := one_block X B (mean_star S z a) (v.herm z a)
    (mean_comm S (v.remote z a) z a) (h _ (v.remote z a))
  simp only [he,sum_add_distrib,sum_sub_distrib,← Matrix.mul_sum,← Matrix.sum_mul,
    m_add,m_sub,m_left,m_right] at e
  unfold L valueOp variance
  rw [sub_sub_cancel]
  exact e

/-- Insert the identity in the square to retain the variance term. -/
theorem retained :
    valueOp S R * X + X * valueOp S R - X + X * variance R ≤ L S X := by
  have e := sum_square S R X 1 v h hx
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp (by convert e using 1; abel)

/-- Bound an agreement sandwich by the primary measurement channel. -/
theorem insertion :
    valueOp S R * X * valueOp S R ≤ L S X := by
  have e := sum_square S R X (valueOp S R) v h hx
  rw [v.value_star,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at e
  have hp := self_nn ((h _ v.var_remote).mul_nonneg hx v.var_pos) v.value_star
  rw [← Matrix.mul_assoc _ X] at hp
  exact sub_nonneg.mp (by convert add_nonneg e hp using 1; abel)

end Channel
end MIPStar.GapFormal.ScalePrice
