import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costcharge.tex eq:capoperators. The geometric
inverse on all complex matrices via a finite-dimensional linear map.
Order comparisons only use Hermitian inputs. -/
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
open Fee

/-- Subtract the discounted mean channel from the identity map (eq:capoperators). -/
def step : Op ι →ₗ[ℝ] Op ι where
  toFun X := X - α • L S X
  map_add' X Y := by rw [L_add,smul_add]; abel
  map_smul' r X := by
    change _ = r • (X-α • L S X)
    rw [L_scale,smul_sub,smul_comm α]
variable {X Y : Op ι}

/-- Evaluate the discounted difference on a matrix (eq:capoperators). -/
lemma step_eq (X : Op ι) : step S X = X - α • L S X := rfl

/-- The discounted difference respects adjoints (eq:capoperators). -/
lemma step_star (X : Op ι) : step S Xᴴ = (step S X)ᴴ := by
  rw [step_eq,step_eq,L_star,conjTranspose_sub,conjTranspose_smul,star_trivial]

/-- A nonpositive discounted difference forces a Hermitian input below zero (eq:capoperators). -/
lemma step_neg (h : Xᴴ = X) (e : step S X ≤ 0) : X ≤ 0 :=
  remove_tail h alpha_pos.le alpha_lt (sub_nonpos.mp e) (L_bound S)

/-- The discounted difference reflects order on Hermitian inputs (eq:capoperators). -/
lemma step_order (h : Xᴴ = X) (k : Yᴴ = Y) (e : step S X ≤ step S Y) : X ≤ Y := by
  apply sub_nonpos.mp
  apply step_neg S (by rw [conjTranspose_sub,h,k])
  rw [map_sub]
  exact sub_nonpos.mpr e

/-- Its Hermitian kernel is trivial (eq:capoperators). -/
lemma trivial_step (h : Xᴴ = X) (e : step S X = 0) : X = 0 :=
  le_antisymm (step_neg S h e.le)
    (step_order S conjTranspose_zero h (by rw [map_zero,e]))

/-- The discounted difference is injective on all complex matrices (eq:capoperators). -/
theorem step_inj : Function.Injective (step S) := by
  intro R T g
  apply sub_eq_zero.mp
  let X := R-T
  have e : step S X = 0 := by rw [show X = R-T from rfl,map_sub,g,sub_self]
  have k : step S Xᴴ = 0 := by rw [step_star,e,conjTranspose_zero]
  have h := trivial_step S (X:=X+Xᴴ)
    (by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm])
    (by rw [map_add,e,k,add_zero])
  have f : step S (Complex.I • (X-Xᴴ)) = 0 := by
    have he : X-Xᴴ = α • L S (X-Xᴴ) :=
      sub_eq_zero.mp (by rw [← step_eq,map_sub,e,k,sub_self])
    rw [step_eq,L_cscale,smul_comm α]
    exact sub_eq_zero.mpr (congrArg (Complex.I • ·) he)
  have h' := trivial_step S (X:=Complex.I • (X-Xᴴ)) (by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
      conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]) f
  have e' := sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left Complex.I_ne_zero)
  rw [← e',← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Finite dimensionality gives surjectivity (eq:capoperators). -/
theorem step_onto : Function.Surjective (step S) :=
  LinearMap.surjective_of_injective (step_inj S)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costcharge.tex eq:capoperators. Construct the positive
inverse of I−αL. The geometric probability law includes a factor 1−α. -/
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
open Fee

/-- Invert the discounted difference by finite dimensional linear algebra (eq:capoperators). -/
def resol := (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).symm.toLinearMap

/-- Normalize the inverse to give the geometric average (eq:capoperators). -/
def geo : Op ι →ₗ[ℝ] Op ι := (1-α) • resol S
variable (X Y : Op ι)

/-- The inverse solves the discounted equation (eq:capoperators). -/
lemma step_resol : step S (resol S X) = X :=
  (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).apply_symm_apply X

/-- The inverse recovers an input from its discounted difference (eq:capoperators). -/
lemma resol_step : resol S (step S X) = X := by
  apply step_inj S
  rw [step_resol]

/-- Apply the discounted difference to the normalized inverse (eq:capoperators). -/
lemma step_geo : step S (geo S X) = (1-α) • X := by
  rw [geo,LinearMap.smul_apply,map_smul,step_resol]

/-- Separate the initial term of the geometric average (eq:capoperators). -/
lemma geo_eq : geo S X = (1-α) • X + α • L S (geo S X) :=
  sub_eq_iff_eq_add.mp (step_geo S X)

/-- The geometric average preserves locality (eq:capoperators). -/
lemma geo_local (h : Local S X) : Local S (geo S X) := by
  intro Z hz
  unfold Commute SemiconjBy
  apply step_inj S
  rw [step_eq,step_eq,L_mul _ _ _ hz,mul_L _ _ _ hz,← Matrix.smul_mul,← Matrix.mul_smul,
    ← Matrix.sub_mul,← Matrix.mul_sub,← step_eq,step_geo,Matrix.smul_mul,Matrix.mul_smul,
    (h Z hz).eq]
variable {X Y}

/-- The inverse preserves Hermitian matrices (eq:capoperators). -/
lemma resol_star (h : Xᴴ = X) : (resol S X)ᴴ = resol S X := by
  apply step_inj S; rw [step_star,step_resol,h]

/-- The inverse preserves positivity (eq:capoperators). -/
lemma resol_pos (h : 0 ≤ X) : 0 ≤ resol S X := by
  apply step_order S conjTranspose_zero (resol_star S h.posSemidef.isHermitian.eq)
  rw [map_zero,step_resol]; exact h

/-- The inverse preserves order (eq:capoperators). -/
lemma resol_mono (h : X ≤ Y) : resol S X ≤ resol S Y := by
  rw [← sub_nonneg,← map_sub]
  exact resol_pos S (sub_nonneg.mpr h)

/-- The geometric average preserves positivity (eq:capoperators). -/
lemma geo_pos (h : 0 ≤ X) : 0 ≤ geo S X :=
  smul_nonneg (sub_nonneg.mpr alpha_lt.le) (resol_pos S h)

/-- The geometric average preserves order (eq:capoperators). -/
lemma geo_mono (h : X ≤ Y) : geo S X ≤ geo S Y := by
  rw [← sub_nonneg,← map_sub]
  exact geo_pos S (sub_nonneg.mpr h)

/-- The geometric average sends the identity below itself (eq:capoperators). -/
lemma geo_one : geo S 1 ≤ 1 := by
  refine step_order S (geo_pos S zero_le_one).posSemidef.isHermitian.eq conjTranspose_one ?_
  rw [step_geo,step_eq,sub_smul,one_smul]
  exact sub_le_sub le_rfl (smul_le_smul_of_nonneg_left (L_upper S) alpha_pos.le)

/-- The geometric average preserves an identity upper bound (eq:capoperators). -/
lemma geo_bound (h : X ≤ 1) : geo S X ≤ 1 := (geo_mono S h).trans (geo_one S)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costcharge.tex eq:charge. Move the whole geometric
inverse across a trace, including in the noncommuting case. -/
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
open Fee
open HS
variable (X Y : Op ι)

/-- The mean channel is symmetric for the trace pairing (eq:charge). -/
theorem L_trace : tr (L S X * Y) = tr (X * L S Y) := by
  simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,tr_sum,turn X Y]

/-- The pinching channel is symmetric for the trace pairing (eq:charge). -/
theorem D_trace : tr (D S X * Y) = tr (X * D S Y) := by
  simp only [D,← m_right,← m_left,mixed_trace,HS.pinch,Matrix.sum_mul,Matrix.mul_sum,
    tr_sum,turn X Y]

/-- The discounted difference is symmetric for the trace pairing (eq:charge). -/
theorem step_trace : tr (step S X * Y) = tr (X * step S Y) := by
  simp only [step_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    tr_sub,tr_smul,L_trace]

/-- The inverse is symmetric for the trace pairing (eq:charge). -/
theorem resol_trace : tr (resol S X * Y) = tr (X * resol S Y) := by
  have e := step_trace S (resol S X) (resol S Y)
  rw [step_resol,step_resol] at e
  exact e.symm

/-- The geometric average is symmetric for the trace pairing (eq:charge). -/
theorem geo_trace : tr (geo S X * Y) = tr (X * geo S Y) := by
  rw [geo,LinearMap.smul_apply,LinearMap.smul_apply,Matrix.smul_mul,Matrix.mul_smul,
    tr_smul,tr_smul,resol_trace]

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex eq:credit. Express the one-sided
operator M in terms of fine readouts before hashing. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 220000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Original two-point leakage operator in eq:jointM. -/
def lossOp := mix (Pts).w fun x => mix (Pts).w fun y =>
  mix (S.lines x).w fun w => errorOp (S.P x w) (S.M y)

/-- The original leakage operator represents the averaged vector leakage (eq:credit). -/
lemma lossOp_form : ip u (lossOp S *ᵥ u) = S.amount u := by
  simp only [lossOp,m_ip,err_form,Scan.amount,Scan.original]

/-- Averaging preserves positivity of the original leakage (eq:credit). -/
theorem lossOp_pos : 0 ≤ lossOp S := by
  unfold lossOp
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y => ?_
  exact mix_nn (S.lines x).pos _ fun w => err_pos (S.P x w) (S.M y)

/-- The original leakage operator is at most the identity (eq:credit). -/
theorem lossOp_le : lossOp S ≤ 1 := by
  unfold lossOp
  refine mix_le (Pts).pos (Pts).total _ fun x =>
    mix_le (Pts).pos (Pts).total _ fun y => ?_
  exact mix_le (S.lines x).pos (S.lines x).total _ fun w => err_le (S.P x w) (S.M y)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex. The wrong effect I−B_h is
a contraction, even at a fixed batch question. -/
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
variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι)
  (r : A → Fin 12) (R : Projectors Digest ι)

/-- Report failure is a positive effect (sec:weighted). -/
lemma penalty_nn (h : Apart P R) : 0 ≤ penalty p P r R := by
  refine sum_nonneg fun b _ => mix_nn p.pos _ fun x => ?_
  have e := err_orth P r R h b x
  exact (HS.gram_nn (err P r R b x)).trans_eq (by rw [e.star,e.sq])

/-- Report failure is at most the identity (sec:weighted). -/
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
open Curve

/-- The hidden line readout and the report commute at each batch (sec:weighted). -/
lemma part_free {t : Batch F} (h : S.free (Q t)) :
    Apart (S.firstP (member b.slots t) (b.hash t.2.2)) (Q t) :=
  fun d x c => coarse_comm _ _ (h d _ x.2) c

/-- Mean batch failure is positive (sec:weighted). -/
lemma miss_nn (h : ∀ t, S.free (Q t)) : 0 ≤ S.miss b Q := by
  unfold Scan.miss
  refine mix_nn (bunch F b.law).pos _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_nn (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

/-- Mean batch failure is at most the identity (sec:weighted). -/
lemma miss_le (h : ∀ t, S.free (Q t)) : S.miss b Q ≤ 1 := by
  unfold Scan.miss
  refine mix_le (bunch F b.law).pos (bunch F b.law).total _ fun t => ?_
  unfold Scan.missAt Scan.loss
  exact penalty_le (S.hidden (member b.slots t))
    (S.firstP (member b.slots t) (b.hash t.2.2)) Prod.fst (Q t) (part_free S b Q (h t))

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:jointM, matrix-order conclusion.
Here the difference T−mU is written as the scaled batch loss. -/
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
variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)

/-- Batch contribution to the combined failure effect (eq:jointM). -/
def batchPart := Fee.scale • S.miss b Q

/-- The scaled batch failure is positive (eq:jointM). -/
lemma batch_pos (g : ∀ t, S.free (Q t)) : 0 ≤ batchPart S b Q :=
  smul_nonneg Fee.sc_pos.le (miss_nn S b Q g)

/-- Evaluate the linear and quadratic batch terms on a vector (eq:jointM). -/
lemma value (g : ∀ t, S.free (Q t)) :
    ip u ((Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2) *ᵥ u) =
    (numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u)) / Scan.denominator := by
  have h := (batch_pos S b Q g).posSemidef.isHermitian.eq
  rw [sub_mulVec,ip_sub_r,smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,form_sq h]
  rw [batchPart,smul_mulVec,ip_smul_r,sq_scale,Fee.s,Fee.K₀]
  have hd := Fee.den_pos
  have hs := Fee.sc_pos
  field_simp

/-- Compare the original leakage with the quadratic in the batch contribution (eq:jointM). -/
theorem joint_order (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    lossOp S ≤ Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2 := by
  have e := (batch_pos S b Q g).posSemidef.isHermitian.eq
  apply form_le (lossOp_pos S).posSemidef.isHermitian.eq
    (by rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_pow,
      star_trivial,star_trivial,e])
  intro v
  rw [lossOp_form,value S v b Q g,le_div_iff₀ Fee.den_pos,mul_comm]
  exact S.joint v b Q g m h

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex. The remaining primary effect is
the geometric average of I−M. Its complement is N in eq:bothprice. -/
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
variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

/-- Complement of the geometrically averaged surviving effect (eq:bothprice). -/
def spent := 1 - geo S (1-lossOp S)

/-- Geometric average after the initial line pinching (eq:bothprice). -/
def tau (X : Op ι) := geo S (D S X)

/-- The original leakage is local to the primary measurements (eq:bothprice). -/
lemma loss_local : Local S (lossOp S) := by
  intro Z hz
  unfold lossOp
  apply Commute.symm
  refine mix_comm (Pts) _ fun x => mix_comm (Pts) _ fun y =>
    mix_comm (S.lines x) _ fun w => ?_
  unfold errorOp
  refine (Commute.one_right _).sub_right (sum_commutes _ _ fun c => ?_)
  exact (pinch_commutes (S.P x w) _ (hz x w) (mean_comm S hz y c)).pow_right 2

/-- The surviving effect is local (eq:bothprice). -/
lemma keep_local : Local S (1-lossOp S) :=
  fun Z hz => (Commute.one_left _).sub_left (loss_local S Z hz)

/-- The spent effect is local (eq:bothprice). -/
lemma spent_local : Local S (spent S) :=
  fun Z hz => (Commute.one_left _).sub_left (geo_local S _ (keep_local S) Z hz)

/-- The spent effect is positive (eq:bothprice). -/
lemma spent_pos : 0 ≤ spent S :=
  sub_nonneg.mpr (geo_bound S (sub_le_self _ (lossOp_pos S)))

/-- The spent effect is at most the identity (eq:bothprice). -/
lemma spent_le : spent S ≤ 1 :=
  sub_le_self _ (geo_pos S (sub_nonneg.mpr (lossOp_le S)))

/-- Initial pinching followed by geometric averaging preserves positivity (eq:bothprice). -/
lemma tau_pos {X : Op ι} (h : 0 ≤ X) : 0 ≤ tau S X := geo_pos S (D_pos S X h)

/-- Express the unspent part as a geometric average (eq:bothprice). -/
lemma one_spent : 1 - spent S = geo S (1-lossOp S) := sub_sub_cancel _ _

/-- Separate the first step of the surviving effect (eq:bothprice). -/
lemma unroll :
    1-spent S = (1-α) • (1-lossOp S) + α • L S (1-spent S) := by
  rw [one_spent]; exact geo_eq S _

/-- The discounted difference of the spent effect includes the primary variance (eq:bothprice). -/
lemma step_spent :
    step S (spent S) = (1-α) • lossOp S + α • variance (primary S) := by
  rw [spent,map_sub,step_geo,step_eq,L_one]
  module

/-- Express the spent effect by the leakage and variance prices (eq:bothprice). -/
theorem price_spent :
    spent S = geo S (lossOp S + Fee.d • variance (primary S)) := by
  apply step_inj S
  rw [step_spent,step_geo,smul_add,smul_smul]
  have e : (1-α)*Fee.d = α := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]
  rw [e]
open HS

/-- Transfer the spent effect across the trace to the averaged input (eq:bothprice). -/
theorem spent_trace (X : Op ι) :
    tr (D S (spent S)*X) = tr (lossOp S * tau S X) +
      Fee.d * tr (variance (primary S) * tau S X) := by
  rw [D_trace,price_spent,geo_trace,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul,tau]

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex. The inequalities for N obtained by
opening just the first step, before the geometric and spectral estimates. -/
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
variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
variable (R : View F ι) (v : Valid S R)
include v

/-- The surviving effect commutes with the remote variance (sec:weighted). -/
lemma keep_comm : Commute (1-spent S) (variance R) :=
  ((Commute.one_left _).sub_left (spent_local S _ v.var_remote))

/-- Bound the spent effect by opening the geometric recurrence once (sec:weighted). -/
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
/-- The line pinching channel preserves differences (sec:weighted). -/
lemma D_sub (X Y : Op ι) : D S (X-Y) = D S X-D S Y := by
  simp only [D,HS.pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Use the retained variance bound in the first pinching step (sec:weighted). -/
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

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothC. Construct the remote
batch view on the true law conditional on the hidden point. -/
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
variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)

include law in
/-- The centered readout satisfies the operator sum of squares bound (eq:bothC). -/
lemma Rj_bound : ∑ a, (Rj p k V a)^2 ≤ 1 := by
  have e (a : F) := Rj_star p k V a
  apply form_le (by simp only [conjTranspose_sum,conjTranspose_pow,e]) conjTranspose_one
  intro u
  rw [sum_mulVec,ip_sum_r,one_mulVec,ip_self]
  exact (sum_congr rfl fun a _ => form_sq (e a) u).le.trans (bessel p k V m law u)

/-- Conditional centered readouts form a valid view (eq:bothC). -/
lemma view_valid (S : Scan F ι) (q : Point F → Draw A)
    (h : ∀ x d, side S ((V x).E d))
    (law : ∀ z f, (q z).E (fun x => f (k x)) = m.random.E f) :
    Valid S (fun z => Rj (q z) k V) where
  herm z a := Rj_star (q z) k V a
  bound z := Rj_bound (q z) k V m (law z)
  remote z a y w c := (Rj_comm (q z) k V
    (D:=(S.P y w).E c) (fun x d => (h x d y w c).symm) a).symm

namespace BatchView
open Curve
variable [Field F] (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b)

/-- A batch paired with its hidden slot index (eq:bothC). -/
abbrev Sample (F : Type) := Batch F × Fin 12

/-- Draw an actual batch and an independent uniform slot (eq:bothC). -/
def draw := (bunch F b.law).product (Draw.uniform (Fin 12))

/-- Point tested at the sampled slot (eq:bothC). -/
def point (x : Sample F) := member b.slots x.1 x.2

/-- Hash function applied at the sampled slot (eq:bothC). -/
def key (x : Sample F) := b.hash x.1.2.2 x.2

/-- Measurement of the sampled slot of the report (eq:bothC). -/
def report (x : Sample F) := slotView (Q x.1) x.2

include h in
/-- The hidden point and its hash have the required product law (eq:bothC). -/
lemma conditionalLaw : Lawful (draw b) (point b) (key b) m.random := by
  intro f
  rw [draw,Draw.product_E]
  exact Hash.marginal b m h f

/-- Condition the batch and slot on the point being tested (eq:bothC). -/
def posterior (z : Point F) := givenAt (draw b) (point b) (key b) m.random (conditionalLaw m b h) z

/-- Build the batch view from the conditional centered readouts (eq:bothC). -/
def view : View F ι := fun z => Rj (posterior m b h z) (key b) (report Q)

set_option maxHeartbeats 180000 in
omit [Field F] in
/-- Slot measurement effects commute with the primary line outcomes (eq:bothC). -/
lemma slot_side (S : Scan F ι) (g : ∀ t, S.free (Q t)) (x : Sample F) (d : Seven) :
    side S ((report Q x).E d) := by
  intro y w c
  exact (coarse_comm (fun v : Digest => v x.2) (Q x.1)
    (D:=(S.P y w).E c) (fun u => (g x.1 u y w c).symm) d).symm

set_option maxHeartbeats 200000 in
/-- The actual batch gives a valid remote view (eq:bothC). -/
theorem valid (S : Scan F ι) (g : ∀ t, S.free (Q t)) :
    Valid S (view m b Q h) := by
  unfold view
  exact view_valid (key b) (report Q) m S (posterior m b h) (slot_side Q S g)
    (key_law (draw b) (point b) (key b) m.random (conditionalLaw m b h))

end BatchView
end Channel
end MIPStar.GapFormal.Dim17
end
