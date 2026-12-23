import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costweighted.tex eq:bothC. Bessel inequality in the
space of centered hash outcomes for the opposite batch projections. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)
variable (u : ι → ℂ) (v : F → ι → ℂ)

include law in
omit [DecidableEq ι] in
/-- Evaluate the second moment of sums grouped by a random hash (eq:bothC). -/
lemma centered_moment :
    p.E (fun x => ∑ d, N₂ (gather (k x) v d)) =
    (1-chi)*(∑ a, N₂ (v a)) + chi*N₂ (∑ a, v a) := by
  rw [law (fun j => ∑ d, N₂ (gather j v d))]
  simp only [Masks.random,Draw.bind_E,Leakage.second,Draw.const]

include law in
/-- Bound the sum of the normalized readout energies by the input energy (eq:bothC). -/
theorem bessel :
    ∑ a, N₂ (Rj p k V a *ᵥ u) ≤ N₂ u := by
  let w (a : F) := Rj p k V a *ᵥ u
  have e := p.mono fun x => local_cost u w (k x) (V x)
  rw [p.scale,p.sum,p.add,p.sub,p.const,p.const,centered_moment p k m law w] at e
  simp only [cross_j p k V u w] at e
  simp only [w,ip_self,← Finset.mul_sum] at e
  norm_num only [chi] at e
  linarith only [e]

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. Rewrite the batch
agreement in terms of the primary mean and one remote output. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] (S : Scan F ι) (f : Fin 12 → Point F)
  (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Express the hidden slot error as one minus the agreement (eq:bothC). -/
lemma on_slot (i : Fin 12) (w : Line F) :
    ∑ b, err (S.firstP f k) Prod.fst Q b (i,w) =
    1 - ∑ a, (S.P (f i) w).E a * (slotView Q i).E (k i a) := by
  simp only [err,wrong,Leakage.right,Function.comp_apply,Scan.firstP,Matrix.sub_mul,Matrix.one_mul,
    sum_sub_distrib,Q.sum,agree Q]

/-- Agreement of a mean point measurement with a hashed report (eq:bothC). -/
def score (x : Point F) (j : FunctionSet F) (V : Projectors Seven ι) :=
  ∑ a, (S.M x).E a * V.E (j a)

/-- Batch loss equals one minus mean agreement over the slots (eq:bothC). -/
lemma loss_as_score :
    S.loss f k Q = 1 - mix (U₁₂).w (fun i => score S (f i) (k i) (slotView Q i)) := by
  rw [Scan.loss,penalty,mix_sum,Scan.hidden,m_bind]
  simp only [m_map,on_slot,m_sub,m_const]
  simp only [score,Scan.M,Leakage.avg,m_sum,m_right]

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. A remote view assigns one
Hermitian contraction per possible first-party letter at the hidden point. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Assign an operator to each point and candidate letter (eq:bothC). -/
abbrev View (F ι : Type) := Point F → F → Op ι
variable (R : View F ι)

/-- Commutation with all primary line outcomes (eq:bothC). -/
def side (D : Op ι) := ∀ z w a, Commute D ((S.P z w).E a)

/-- Hermitian remote coefficients with bounded sum of squares (eq:bothC). -/
structure Valid : Prop where
  herm : ∀ z a, (R z a)ᴴ = R z a
  bound : ∀ z, ∑ a, (R z a)^2 ≤ 1
  remote : ∀ z a, side S (R z a)

/-- Agreement operator of the primary measurement and a remote view (eq:bothC). -/
def valueOp :=
  mix (Pts).w fun z => ∑ a, (S.M z).E a * R z a

/-- Deficit in the mean sum of squared remote operators (eq:bothC). -/
def variance := 1 - mix (Pts).w fun z => ∑ a, (R z a)^2

omit [Nonempty F] in
/-- A remote operator commutes with each averaged point effect (eq:bothC). -/
lemma mean_comm {D : Op ι} (h : side S D) (z : Point F) (a : F) :
    Commute D ((S.M z).E a) := mix_comm (S.lines z) _ fun w => h z w a

omit [Nonempty F] in
/-- Each averaged point effect is Hermitian (eq:bothC). -/
lemma mean_star (z : Point F) (a : F) : ((S.M z).E a)ᴴ = (S.M z).E a :=
  ((S.M z).posSemidef a).isHermitian.eq

namespace Valid
variable {S R} (h : Valid S R)
include h

/-- Agreement with a valid view is Hermitian (eq:bothC). -/
lemma value_star : (valueOp S R)ᴴ = valueOp S R := by
  apply m_herm
  intro z
  rw [conjTranspose_sum]
  exact sum_congr rfl fun a _ => by
    rw [conjTranspose_mul,h.herm,mean_star,(mean_comm S (h.remote z a) z a).eq]

/-- The variance of a valid view is positive semidefinite (eq:bothC). -/
lemma var_pos : 0 ≤ variance R :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ h.bound)

/-- The variance commutes with all primary line outcomes (eq:bothC). -/
lemma var_remote : side S (variance R) := by
  intro z w a
  apply Commute.symm
  refine (Commute.one_right _).sub_right (mix_comm (Pts) _ fun x => ?_)
  exact sum_commutes _ _ fun c => ((h.remote x c z w a).symm).pow_right 2

end Valid
end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. The primary opposite
view is the mean field POVM. Its agreement is a positive contraction. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
variable (D : Scan F ι)

/-- Require the two families of line projectors to commute (eq:bothC). -/
def Oppose := ∀ z w a, side S ((D.P z w).E a)

/-- Use the opposite mean point measurement as a view (eq:bothC). -/
def primary : View F ι := fun z => (D.M z).E

omit [Nonempty F] in
/-- A mean point effect is positive (eq:bothC). -/
lemma mean_pos (z : Point F) (a : F) : 0 ≤ (S.M z).E a :=
  ((S.M z).posSemidef a).nonneg

omit [Nonempty F] in
/-- A mean point effect is at most the identity (eq:bothC). -/
lemma mean_le (z : Point F) (a : F) : (S.M z).E a ≤ 1 := by
  rw [← (S.M z).sum_eq_one]
  exact single_le_sum (f:=(S.M z).E) (fun a _ => mean_pos S z a) (mem_univ _)

omit [Nonempty F] in
/-- The squared mean point effects sum to at most the identity (eq:bothC). -/
lemma mean_sq (z : Point F) : ∑ a, ((S.M z).E a)^2 ≤ 1 :=
  (sum_le_sum fun a _ => sq_contr (mean_pos S z a) (mean_le S z a)).trans_eq
    (S.M z).sum_eq_one
variable (h : Oppose S D)
include h

omit [Nonempty F] in
/-- Commuting line families give a valid primary view (eq:bothC). -/
lemma main_valid : Valid S (primary D) where
  herm := mean_star D
  bound := mean_sq D
  remote z a y w c :=
    (mix_comm (D.lines z) (fun v => (D.P z v).E a)
      (fun v => (h z v a y w c).symm)).symm

/-- Primary agreement is positive (eq:bothC). -/
theorem main_pos : 0 ≤ valueOp S (primary D) := by
  unfold valueOp
  refine mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => ?_
  exact (mean_comm S ((main_valid S D h).remote z a) z a).symm.mul_nonneg
    (mean_pos S z a) (mean_pos D z a)

/-- Primary agreement is at most the identity (eq:bothC). -/
theorem main_le : valueOp S (primary D) ≤ 1 := by
  unfold valueOp
  refine mix_le (Pts).pos (Pts).total _ fun z => ?_
  refine (sum_le_sum ?_).trans_eq (S.M z).sum_eq_one
  intro a _
  have hc := (mean_comm S ((main_valid S D h).remote z a) z a).symm
  have e := ((Commute.one_right _).sub_right hc).mul_nonneg (mean_pos S z a)
    (sub_nonneg.mpr (mean_le D z a))
  rw [Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp e

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. Keep the full
mean-square discrepancy of the two remote views in the mixture. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. Orthogonality and Jensen
for a family of remote coefficients, including their difference. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] (P : Projectors A ι) (T : A → Op ι)
variable [Nonempty F] (S : Scan F ι) (R : View F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Write the agreement as an average over individual lines (eq:bothC). -/
lemma raw_value : valueOp S R = mix (Pts).w fun z =>
    mix (S.lines z).w fun w => aligned (S.P z w) (R z) := by
  simp only [valueOp,Scan.M,Leakage.avg,aligned,m_sum,m_right]

/-- Bound the agreement square by the mean sum of coefficient squares (eq:bothC). -/
theorem view_square (h : ∀ z a, (R z a)ᴴ = R z a)
    (k : ∀ z a, side S (R z a)) :
    (valueOp S R)^2 ≤ mix (Pts).w fun z => ∑ a, (R z a)^2 := by
  have he (z w) := aligned_star (S.P z w) (R z) (h z) (fun a => k z a z w a)
  rw [raw_value]
  refine (m_jensen _ _ (fun z => m_herm (S.lines z) _ (he z))).trans ?_
  refine m_mono _ fun z => (m_jensen _ _ (he z)).trans ?_
  rw [← m_const (S.lines z) (∑ a, (R z a)^2)]
  exact m_mono _ fun w => aligned_cap _ _ (h z) (fun a => k z a z w a)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. The two advertised
bounds on the opposite variance, before discarding either credit. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex. The two channels on primary
operators. A conditional average in an insertion costs a positive square. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
variable (X : Op ι)

/-- Sandwich the input by the averaged point effects (sec:weighted). -/
def L := mix (Pts).w fun z => ∑ a, (S.M z).E a * X * (S.M z).E a

/-- Average the pinching by the actual line projectors (sec:weighted). -/
def D := mix (Pts).w fun z => mix (S.lines z).w fun w => HS.pinch (S.P z w) X

/-- Compare the mean measurement channel with the line pinching channel (sec:weighted). -/
theorem compare_channels (h : 0 ≤ X) : L S X ≤ D S X := by
  unfold L D
  refine m_mono _ fun z => ?_
  simp only [HS.pinch,m_sum]
  exact sum_le_sum fun a _ => mean_sandwich X (S.lines z)
    (fun w => (S.P z w).E a) (fun w => (HS.orth _ _).star) h

/-- The mean measurement channel preserves order (sec:weighted). -/
lemma L_mono {X Y : Op ι} (h : X ≤ Y) : L S X ≤ L S Y := by
  unfold L
  refine m_mono _ fun z => sum_le_sum fun a _ => ?_
  simpa only [mean_star] using HS.push_le h ((S.M z).E a)

/-- The line pinching channel fixes the identity (sec:weighted). -/
lemma D_one : D S 1 = 1 := by simp only [D,HS.pinch_one,m_const]

/-- The image of the identity records the primary variance (sec:weighted). -/
lemma L_one : L S 1 = 1 - variance (primary S) := by
  simp only [L,variance,primary,Matrix.mul_one,pow_two,sub_sub_cancel]

/-- The mean measurement channel preserves positivity (sec:weighted). -/
lemma L_pos (h : 0 ≤ X) : 0 ≤ L S X := by
  simpa [L,mix] using L_mono S h

/-- The line pinching channel preserves positivity (sec:weighted). -/
lemma D_pos (h : 0 ≤ X) : 0 ≤ D S X :=
  (L_pos S X h).trans (compare_channels S X h)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex, following eq:bothC. Complete a
square in all letter blocks. At the identity this retains the opposite
variance. At the mean it bounds the averaged channel from below. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
variable (R : View F ι) (X B : Op ι)

/-- Primary operator commuting with every operator that commutes with the original primary
projections (eq:bothC). -/
def Local (Y : Op ι) := ∀ Z, side S Z → Commute Y Z
variable (v : Valid S R) (h : Local S X) (hx : 0 ≤ X)
include v h hx

/-- Sum the positive squares over points and letters (eq:bothC). -/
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

/-- Insert the identity in the square to retain the variance term (eq:bothC). -/
theorem retained :
    valueOp S R * X + X * valueOp S R - X + X * variance R ≤ L S X := by
  have e := sum_square S R X 1 v h hx
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp (by convert e using 1; abel)

/-- Bound an agreement sandwich by the primary measurement channel (eq:bothC). -/
theorem insertion :
    valueOp S R * X * valueOp S R ≤ L S X := by
  have e := sum_square S R X (valueOp S R) v h hx
  rw [v.value_star,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul] at e
  have hp := self_nn ((h _ v.var_remote).mul_nonneg hx v.var_pos) v.value_star
  rw [← Matrix.mul_assoc _ X] at hp
  exact sub_nonneg.mp (by convert add_nonneg e hp using 1; abel)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costcharge.tex eq:capoperators. Linear structure
and covariance of the primary directional channel. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
variable (X Y : Op ι)

/-- The mean channel preserves sums (eq:capoperators). -/
lemma L_add : L S (X+Y) = L S X+L S Y := by
  simp only [L,Matrix.mul_add,Matrix.add_mul,sum_add_distrib,m_add]

/-- The mean channel preserves differences (eq:capoperators). -/
lemma L_sub : L S (X-Y) = L S X-L S Y := by
  simp only [L,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Real scaling commutes with the mean channel (eq:capoperators). -/
lemma L_scale (t : ℝ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]

/-- Complex scaling commutes with the mean channel (eq:capoperators). -/
lemma L_cscale (t : ℂ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,mix]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ t _

/-- The mean channel respects adjoints (eq:capoperators). -/
lemma L_star : L S Xᴴ = (L S X)ᴴ := by
  simp only [L,mix,conjTranspose_sum,conjTranspose_smul,star_trivial,conjTranspose_mul,
    mean_star,Matrix.mul_assoc]

/-- The mean channel sends the identity below itself (eq:capoperators). -/
lemma L_upper : L S 1 ≤ 1 :=
  (compare_channels S 1 zero_le_one).trans_eq (D_one S)

/-- The mean channel preserves a nonnegative scalar upper bound (eq:capoperators). -/
lemma L_bound {A : Op ι} (r : ℝ) (hr : 0 ≤ r) (h : A ≤ r • (1 : Op ι)) :
    L S A ≤ r • (1 : Op ι) := by
  refine (L_mono S h).trans ?_
  rw [L_scale]
  exact smul_le_smul_of_nonneg_left (L_upper S) hr

/-- Move a remote right factor outside the channel (eq:capoperators). -/
lemma L_mul (h : side S Y) : L S (X*Y) = L S X*Y := by
  have e (z a) : (S.M z).E a * (X*Y) * (S.M z).E a =
      (S.M z).E a * X * (S.M z).E a * Y := by
    simp only [Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.sum_mul,m_right]

/-- Move a remote left factor outside the channel (eq:capoperators). -/
lemma mul_L (h : side S Y) : L S (Y*X) = Y*L S X := by
  have e (z a) : (S.M z).E a * (Y*X) * (S.M z).E a =
      Y * ((S.M z).E a * X * (S.M z).E a) := by
    simp only [← Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.mul_sum,m_left]

end Channel
end MIPStar.GapFormal.Dim17
end
