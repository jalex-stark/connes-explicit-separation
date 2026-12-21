import Connes.GapFormal.GeometricTrace

/-! Dinur/paper/costweighted.tex. The wrong effect I−B_h is
a contraction, even at a fixed batch question (sec:weighted). -/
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
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (r : A → Fin 12) (R : Projectors Digest ι)

/-- Report failure is a positive effect. -/
lemma penalty_nn (h : Apart P R) : 0 ≤ penalty p P r R := by
  refine sum_nonneg fun b _ => mix_nn p.pos _ fun x => ?_
  have e := err_orth P r R h b x
  exact (HS.gram_nn (err P r R b x)).trans_eq (by rw [e.star,e.sq])

/-- Report failure is at most the identity. -/
lemma penalty_le (h : Apart P R) : penalty p P r R ≤ 1 := by
  apply form_le (penalty_nn p P r R h).posSemidef.isHermitian.eq conjTranspose_one
  intro u
  rw [one_mulVec,ip_self,← paid_sum p P u r R h,← resolve R u]
  refine sum_le_sum fun b _ => ?_
  calc
    _ ≤ p.E (fun _ => N₂ (R.E b *ᵥ u)) := by
      exact p.mono fun x => (wrong_orth P (b ∘ r) x).contract _
    _ = _ := p.const _

variable [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

open Curve

/-- The hidden line readout and the report commute at each batch. -/
lemma part_free {t : Batch F} (h : S.free (Q t)) :
    Apart (S.firstP (member b.slots t) (b.hash t.2.2)) (Q t) :=
  fun d x c => coarse_comm _ _ (h d _ x.2) c

/-- Mean batch failure is positive. -/
lemma miss_nn (h : ∀ t, S.free (Q t)) : 0 ≤ S.miss b Q := by
  unfold Scan.miss
  refine mix_nn (bunch F b.law).pos _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_nn (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

/-- Mean batch failure is at most the identity. -/
lemma miss_le (h : ∀ t, S.free (Q t)) : S.miss b Q ≤ 1 := by
  unfold Scan.miss
  refine mix_le (bunch F b.law).pos (bunch F b.law).total _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_le (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

end

/-! Dinur/paper/costweighted.tex eq:jointM, matrix-order conclusion.
Here the difference T−mU is written as the scaled batch loss. -/
section
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Batch contribution to the combined failure effect. -/
def batchPart := Fee.scale • S.miss b Q

/-- The scaled batch failure is positive. -/
lemma batch_pos (g : ∀ t, S.free (Q t)) : 0 ≤ batchPart S b Q :=
  smul_nonneg Fee.sc_pos.le (miss_nn S b Q g)

/-- Evaluate the linear and quadratic batch terms on a vector. -/
lemma value (g : ∀ t, S.free (Q t)) :
    ip u ((Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2) *ᵥ u) =
    (numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u)) / Scan.denominator := by
  have h := (batch_pos S b Q g).posSemidef.isHermitian.eq
  rw [sub_mulVec,ip_sub_r,smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,form_sq h]
  rw [batchPart,smul_mulVec,ip_smul_r,sq_scale,Fee.s,Fee.K₀]
  have hd := Fee.den_pos
  have hs := Fee.sc_pos
  field_simp

/-- Compare the original leakage with the quadratic in the batch contribution. -/
theorem joint_order (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    lossOp S ≤ Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2 := by
  have e := (batch_pos S b Q g).posSemidef.isHermitian.eq
  apply form_le (lossOp_pos S).posSemidef.isHermitian.eq
    (by rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_pow,
      star_trivial,star_trivial,e])
  intro v
  rw [lossOp_form,value S v b Q g,le_div_iff₀ Fee.den_pos,mul_comm]
  exact S.joint v b Q g m h

end

/-! The remaining primary effect is
the geometric average of I−M. Its complement is N in eq:bothprice. -/
section
variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

section

/-- Complement of the geometrically averaged surviving effect. -/
def spent := 1 - geo S (1-lossOp S)
/-- Geometric average after the initial line pinching. -/
def tau (X : Op ι) := geo S (D S X)

/-- The original leakage is local to the primary measurements. -/
lemma loss_local : Local S (lossOp S) := by
  intro Z hz
  unfold lossOp
  apply Commute.symm
  refine mix_comm (Pts) _ fun x => mix_comm (Pts) _ fun y =>
    mix_comm (S.lines x) _ fun w => ?_
  unfold errorOp
  refine (Commute.one_right _).sub_right (sum_commutes _ _ fun c => ?_)
  exact (pinch_commutes (S.P x w) _ (hz x w) (mean_comm S hz y c)).pow_right 2

/-- The surviving effect is local. -/
lemma keep_local : Local S (1-lossOp S) :=
  fun Z hz => (Commute.one_left _).sub_left (loss_local S Z hz)

/-- The spent effect is local. -/
lemma spent_local : Local S (spent S) :=
  fun Z hz => (Commute.one_left _).sub_left (geo_local S _ (keep_local S) Z hz)

/-- The spent effect is positive. -/
lemma spent_pos : 0 ≤ spent S :=
  sub_nonneg.mpr (geo_bound S (sub_le_self _ (lossOp_pos S)))

/-- The spent effect is at most the identity. -/
lemma spent_le : spent S ≤ 1 :=
  sub_le_self _ (geo_pos S (sub_nonneg.mpr (lossOp_le S)))

/-- Initial pinching followed by geometric averaging preserves positivity. -/
lemma tau_pos {X : Op ι} (h : 0 ≤ X) : 0 ≤ tau S X := geo_pos S (D_pos S X h)

/-- Express the unspent part as a geometric average. -/
lemma one_spent : 1 - spent S = geo S (1-lossOp S) := sub_sub_cancel _ _

/-- Separate the first step of the surviving effect. -/
lemma unroll :
    1-spent S = (1-α) • (1-lossOp S) + α • L S (1-spent S) := by
  rw [one_spent]; exact geo_eq S _

/-- The discounted difference of the spent effect includes the primary variance. -/
lemma step_spent :
    step S (spent S) = (1-α) • lossOp S + α • variance (primary S) := by
  rw [spent,map_sub,step_geo,step_eq,L_one]
  module

/-- Express the spent effect by the leakage and variance prices. -/
theorem price_spent :
    spent S = geo S (lossOp S + Fee.d • variance (primary S)) := by
  apply step_inj S
  rw [step_spent,step_geo,smul_add,smul_smul]
  have e : (1-α)*Fee.d = α := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]
  rw [e]

open HS
/-- Transfer the spent effect across the trace to the averaged input. -/
theorem spent_trace (X : Op ι) :
    tr (D S (spent S)*X) = tr (lossOp S * tau S X) +
      Fee.d * tr (variance (primary S) * tau S X) := by
  rw [D_trace,price_spent,geo_trace,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul,tau]

end

/-! The inequalities for N obtained by
opening just the first step, before the geometric and spectral estimates (sec:weighted). -/
variable (R : View F ι) (v : Valid S R)

include v

/-- The surviving effect commutes with the remote variance. -/
lemma keep_comm : Commute (1-spent S) (variance R) :=
  ((Commute.one_left _).sub_left (spent_local S _ v.var_remote))

/-- Bound the spent effect by opening the geometric recurrence once. -/
lemma next_step :
    spent S ≤ (1-α) • lossOp S + α • (1 - (valueOp S R)^2) +
      α • (valueOp S R * spent S * valueOp S R) := by
  have he := insertion S R (1-spent S) v
    (fun Z hz => (Commute.one_left _).sub_left (spent_local S Z hz))
    (sub_nonneg.mpr (spent_le S))
  have k := add_le_add (le_refl ((1-α) • (1-lossOp S)))
    (smul_le_smul_of_nonneg_left he alpha_pos.le)
  rw [← unroll] at k
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← pow_two] at k
  rw [le_sub_iff_add_le] at k
  rw [← sub_nonneg]
  convert sub_nonneg.mpr k using 1
  module

omit v in
/-- The line pinching channel preserves differences. -/
lemma D_sub (X Y : Op ι) : D S (X-Y) = D S X-D S Y := by
  simp only [D,HS.pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Use the retained variance bound in the first pinching step. -/
theorem open_first :
    D S (spent S) ≤ (2:ℝ) • (1-valueOp S R) +
    valueOp S R * spent S * valueOp S R - (1-valueOp S R) * spent S * (1-valueOp S R)
      - (1-spent S) * variance R := by
  have e := sub_nonneg.mpr (spent_le S)
  have g := (retained S R (1-spent S) v
    (fun Z hz => (Commute.one_left _).sub_left (spent_local S Z hz)) e).trans
      (compare_channels S _ e)
  rw [D_sub,D_one,le_sub_iff_add_le] at g
  rw [← sub_nonneg]
  convert sub_nonneg.mpr g using 1
  rw [two_smul]
  noncomm_ring

end

/-! Interface between the operator
bounds from the two measurements and the spectral test for eq:bothprice.
V is the primary variance on the opposite space and E is D(N). -/
open Fee

variable [DecidableEq ι]

/-- Linear scalar term and quadratic batch term retained in the recurrence. -/
def reserve (T U : Op ι) :=
  (Fee.s*Fee.m) • U + K₀ • (T-Fee.m • U)^2

/-- Operator bounds and recurrences needed by the joint spectral comparison. -/
structure Joint (T U C V N E : Op ι) : Prop where
  tp : 0 ≤ T
  tu : T ≤ (1+ε) • (1 : Op ι)
  up : 0 ≤ U
  uu : U ≤ 1
  cp : 0 ≤ C
  lower : Fee.m • V + (Fee.m/(1-Fee.m)) • (T-U)^2 ≤ C
  upper : C ≤ 1 - (1-T)^2
  np : 0 ≤ N
  nu : N ≤ 1
  free : Commute (1-N) C
  recurrence :
    N ≤ (1-α) • (Fee.s • T - reserve T U) + α • (1-(1-T)^2) + α • ((1-T)*N*(1-T))
  start :
    E ≤ (2:ℝ) • T + (1-T)*N*(1-T) - T*N*T - (1-N)*C

namespace Joint
variable {T U C V N E : Op ι} (j : Joint T U C V N E)
include j

/-- The complement of the mixed loss is Hermitian. -/
lemma ys : (1-T)ᴴ = 1-T := by
    rw [conjTranspose_sub,conjTranspose_one,j.tp.posSemidef.isHermitian.eq]
/-- The square of the complement is bounded by the identity. -/
lemma ysquare : (1-T)^2 ≤ 1 := sub_nonneg.mp (j.cp.trans j.upper)
/-- The batch component of the mixed loss is Hermitian. -/
lemma budget_star : (T-Fee.m • U)ᴴ = T-Fee.m • U := by
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,j.tp.posSemidef.isHermitian.eq,
    j.up.posSemidef.isHermitian.eq]

/-- The retained terms form a positive operator. -/
lemma reserve_pos : 0 ≤ reserve T U :=
  add_nonneg (smul_nonneg (mul_nonneg s_pos.le m_pos.le) j.up)
    (smul_nonneg K_pos.le (Channel.sq_pos j.budget_star))

/-- The spent effect commutes with the mixed variance. -/
lemma nc : Commute N C := by
  have h := j.free
  unfold Commute SemiconjBy at h
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one] at h
  exact sub_right_inj.mp h

end Joint

end Channel
end MIPStar.GapFormal.ScalePrice
