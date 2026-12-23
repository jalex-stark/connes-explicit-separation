import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.FlowCompare
import Connes.HalfGap.Decoder.FlowPenalty
import Connes.HalfGap.Decoder.FlowSlope
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.RampScan
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costwhole.tex with costweighted.tex eq:deduct. Explicit total
allowance for the two tests, keeping the incoming directional drift. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))

/-- Target for the common-action block price. The whole test has weight U−1 (eq:deduct). -/
def BlockPrice (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-ScalePrice.Grove.Bill.keep)*energy S X ≤
    c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X)) +
      (mult-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex, sorted version of costflow.tex eq:gupp. -/
def Scored : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    θ ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- Use the scored collision estimate to pay for the normalized point test (eq:deduct). -/
lemma point_score (s : Scored m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 1-collision S X + tr (P₁*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  linarith only [s X h q,e,r]

/-- Use the block price and the incoming effort to pay for both tests (eq:deduct). -/
lemma incoming_price (w : BlockPrice S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-ScalePrice.Grove.Bill.keep)*energy S X ≤
    tr (chargeOp m*(X*X)) + (mult-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [mult,θ,lam] : 0 ≤ (mult-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:rupper, using the sorted collision and whole-test
improvements and retaining the deficit at each pinching. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "P₁" => (Ramp.priceOp S (chargeOp m))

/-- Local point estimate from a sorted density score and a block price (eq:rupper). -/
theorem sufficient (s : Scored m) (w : BlockPrice S) : Sufficient S P₁ := by
  intro T B V a k g
  obtain ⟨u,v⟩ := k.tests g
  have f := mul_le_mul_of_nonneg_left v (by norm_num [mult] : 0 ≤ mult-1)
  have h := mul_le_mul_of_nonneg_left (point_score m s B k.pos (k.normalized g)) g.le
  have r := mul_le_mul_of_nonneg_left (loss_after S a B k.pos) mult_pos.le
  have b := incoming_price m w B k.pos V k.valid
  have c := k.price a g (charge_pos m)
  have e : payoff S T B V = tr ((1-T)*(B*B))-lam*effort S B V := by
    rw [payoff,k.star]
  have l := congrArg (fun t : ℝ => (mult-θ)*t) e
  unfold slack
  linarith only [u,f,h,r,b,c,l]

/-- Derive the decoder's static comparison from the collision and block estimates (eq:rupper). -/
theorem static_from_tests (s : Scored m) (w : BlockPrice S) : Ramp.Static S (chargeOp m) :=
  player_static m (sufficient m s w)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex. Subunitality at zero eigenvalues and the cross-entry formula. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

/-- Reducing the point measurement gives a feasible auxiliary action (sec:flow). -/
lemma valid (S : Scan F ι) (k : Exact Q (eig a)) :
    Flow.Valid (fun x i => reduce a Q ((S.M x).E i)) := by
  refine ⟨fun x i => reduce_pos a Q (mean_pos S x i),fun x => ?_⟩
  rw [reduce_sum,(S.M x).sum_eq_one]
  exact reduce_one a Q k

/-- Bound least effort using the explicitly constructed common action (eq:embedded). -/
lemma common_upper [Nonempty F] (S : Scan F ι) (k : Exact Q (eig a)) :
    2*least S X ≤ tr (X*X) - Q.avg (fun u => tr (image a Q u * L S (image a Q u))) := by
  refine le_trans (mul_le_mul_of_nonneg_left (least_le S X _ (valid a Q S k))
    (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq ?_)
  simp only [effort_eq _ _ _ a.posSemidef.isHermitian.eq,embedded a Q k (mean_pos _ _ _),
    L_pair,Grid.draw,Grid.sum]

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex eq:blockloss. A single finite rule for all the
pinched matrices and their pieces at the fixed starting matrix. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)

/-- One rule for all prompts, blocks and paired spectra (eq:blockloss). -/
structure Book (S : Scan F ι) : Prop where
  rule : ∀ x l, Rule Q h (S.P x l)
  pair : ∀ x l y r, Link (pinch_pos (S.P x l) h) (pinch_pos (S.P y r) h) Q

/-- Construct a finite common rule for the entire family of tests (eq:blockloss). -/
theorem exists_book (S : Scan F ι) : ∃ W : Scheme, Book W h S := by
  let s (i : Point F × Line F × Option F × ι) := spectrumList h (S.P i.1 i.2.1) i.2.2
  obtain ⟨W,k⟩ := exact_scheme s
  have l (x : Point F) (w : Line F) : Rule W h (S.P x w) :=
    ⟨fun i j => k (x,w,none,i) (x,w,none,j),
      fun p i j => k (x,w,some p,i) (x,w,some p,j)⟩
  exact ⟨W,l,fun x w y r =>
    ⟨(l x w).total,(l y r).total,fun i j => k (x,w,none,i) (y,r,none,j)⟩⟩

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex eq:blockloss for a fixed first prompt. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Squared norm minus the correlation preserved by the mean channel (eq:blockloss). -/
def loss (Z : Op ι) := sqF Z - tr (Z*L S Z)

/-- Integrated loss of the embedded pinching (eq:blockloss). -/
def charge := Q.avg (fun u => loss S (sample Q h P u))

/-- Mean trace of the pinching defects weighted by the squared input (eq:blockloss). -/
def spill (H : Op ι) := (Pts).E (fun x => ∑ i, tr (defectOp P ((S.M x).E i)*H^2))

/-- Separate the pinched mass from the integrated preserved correlation (eq:blockloss). -/
lemma charge_eq (k : Rule Q h P) :
    charge Q h P S = tr (pinch P H * pinch P H) -
      Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) := by
  have e := norm_moment _ Q k.total 1
  simp only [Matrix.mul_one] at e
  unfold charge loss
  rw [Grid.sub]
  congr 1
  unfold sample
  exact e.trans (by rw [sqF,dot,(pinch_pos P h).posSemidef.isHermitian.eq])

/-- The defect price covers the integrated loss from using separate outcomes (eq:blockloss). -/
lemma sum_loss (k : Rule Q h P) :
    Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) -
      ∑ i, Q.avg (fun u => tr (slice Q h P i u*L S (slice Q h P i u))) ≤ spill P S H := by
  simp only [L_pair,Grid.draw,Grid.sum,← Draw.sum,← Draw.sub,spill]
  apply Draw.mono
  intro x
  rw [sum_comm,← sum_sub_distrib]
  exact sum_le_sum fun i _ => leak_mean Q h P k (mean_star S x i)

/-- Pay for the separate tests by the common loss and defect price (eq:blockloss). -/
lemma piece_price (k : Rule Q h P) :
    2*(∑ i, least S (Flow.part P H i)) ≤ charge Q h P S + spill P S H := by
  have e := sum_le_sum (s := univ) fun i _ =>
    common_upper (Flow.part_pos H P h i) Q S (k.piece i)
  rw [← Finset.mul_sum,sum_sub_distrib,← tr_sum,part_sum] at e
  have l := sum_loss Q h P S k
  rw [charge_eq Q h P S k]
  unfold slice at l
  linarith only [e,l]

/-- Pay for the whole test using the common loss alone (eq:blockloss). -/
lemma whole_price (k : Rule Q h P) :
    2*least S (pinch P H) ≤ charge Q h P S := by
  rw [charge_eq Q h P S k]
  exact common_upper _ Q S k.total

/-- Average the integrated loss over the sampled prompts (eq:blockloss). -/
def average := Flow.readings S (fun P => charge Q h P S)

/-- The averaged defect price equals the trace of the leakage operator (eq:blockloss). -/
lemma spill_eq (H : Op ι) :
    Flow.readings S (fun P => spill P S H) = tr (leaked S * H^2) := by
  simp only [Flow.readings,spill,leaked,← m_right,mixed_trace,Finset.sum_mul,tr_sum]
  exact (Pts).cong fun x => Draw.flip _ _ _

/-- Bound the whole and separate mean efforts by the same integrated loss (eq:blockloss). -/
theorem mean_prices (k : Book Q h S) :
    2*whole S H ≤ average Q h S ∧
      2*pieces S H ≤ average Q h S + tr (leaked S * H^2) := by
  have e := (Pts).mono fun x =>
    (S.lines x).mono fun l => whole_price Q h (S.P x l) S (k.rule x l)
  have f := (Pts).mono fun x =>
    (S.lines x).mono fun l => piece_price Q h (S.P x l) S (k.rule x l)
  simp only [Draw.scale,Draw.add] at e f
  rw [← spill_eq]
  exact ⟨e,f⟩

/-- The preserved correlation is convex under averaging Hermitian inputs (eq:blockloss). -/
lemma preserved_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    tr (mix p.w T * L S (mix p.w T)) ≤ p.E (fun i => tr (T i * L S (T i))) := by
  simp only [L_pair]
  rw [Draw.flip p]
  refine (Pts).mono fun x => ?_
  rw [Draw.sum]
  refine sum_le_sum fun j _ => ?_
  let M := (S.M x).E j
  have a := mean_pos S x j
  have e := sub_nonneg.mp (mpos p (fun i => sandwich a (T i)))
  have w : mix p.w (fun i => sandwich a (T i)) = sandwich a (mix p.w T) := by
    simp only [sandwich,m_left,m_right]
  rw [w,sand_sq a (m_herm p T g)] at e
  have v (Z : Op ι) : tr (M*Z*M*Z) = tr (Z*M*Z*M) := by
    rw [cycle]; simp only [Matrix.mul_assoc]
  change tr (M*_*M*_) ≤ _ at e
  simp only [sand_sq a (g _)] at e
  simpa only [M,show ∀ Z, tr ((S.M x).E j*Z*(S.M x).E j*Z) =
    tr (Z*(S.M x).E j*Z*(S.M x).E j) from v] using e

/-- Control average loss by variance plus the loss of the mean (eq:blockloss). -/
lemma loss_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    p.E (fun i => loss S (T i)) ≤ varM p T + loss S (mix p.w T) := by
  simp only [loss,Draw.sub,varM]
  linarith only [preserved_mix S p T g]

/-- The full loss is an average of the conditional mismatch costs (eq:blockloss). -/
lemma loss_eq {U : Op ι} (s : Uᴴ = U) :
    loss S U = (Pts).E (fun x => localCost (S.lines x) (S.P x) U) := by
  simp only [loss,L_pair,local_trace _ _ s,Draw.sub,Draw.const,Scan.M]

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex, conditional and unconditional second moments. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
open Real
variable (p : Draw A) (T : A → Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Conditional mean of the images at each point (sec:flow). -/
def atX (u : ℝ) (x : Point F) := barycenter Q h (S.lines x) (S.P x) u

/-- Overall mean of the images (sec:flow). -/
def center (u : ℝ) := mix (Pts).w (atX Q h S u)

/-- Mean conditional variance within points (sec:flow). -/
def intra (u : ℝ) := (Pts).E fun x => scatter Q h (S.lines x) (S.P x) u

/-- Variation of the conditional means between points (sec:flow). -/
def variety (u : ℝ) := varM (Pts) (atX Q h S u)

/-- Mean mismatch evaluated at the individual point means (sec:flow). -/
def selfCost (u : ℝ) := (Pts).E fun x => gapCost Q h (S.lines x) (S.P x) u

/-- Loss evaluated at the overall mean image (sec:flow). -/
def budget (u : ℝ) := loss S (center Q h S u)

/-- The within-point variance is nonnegative (sec:flow). -/
lemma intra_nn (u : ℝ) : 0 ≤ intra Q h S u := (Pts).nn fun _ => mpos _ _

/-- The between-point variance is nonnegative (sec:flow). -/
lemma variety_nn (u : ℝ) : 0 ≤ variety Q h S u := mpos _ _

/-- The local mismatch average is nonnegative (sec:flow). -/
lemma self_nn' (u : ℝ) : 0 ≤ selfCost Q h S u := (Pts).nn fun _ => local_nn _ _ _

/-- The overall mean image is positive (sec:flow). -/
lemma center_nn (u : ℝ) : 0 ≤ center Q h S u := mix_nn (Pts).pos _ fun _ => bary_nn _ _ _ _ _

/-- Bound root loss at the overall mean by local mismatch and movement (sec:flow). -/
lemma budget_cap (u : ℝ) :
    √(budget Q h S u) ≤ √(selfCost Q h S u) + √(variety Q h S u) := by
  rw [budget,loss_eq S (center_nn Q h S u).posSemidef.isHermitian.eq,variety,← Block.centered]
  exact (Pts).lift_add (fun x => local_move (S.lines x) (S.P x)
    (atX Q h S u x) (center Q h S u)) (fun _ => local_nn _ _ _) (fun _ => sqF_nn _)

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex eq:blockloss, splitting around the global mean. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Real

/-- Control integrated loss at the overall mean using the between-point variation (eq:blockloss). -/
theorem move_cap :
    √(Q.avg (budget Q h S)) ≤ √(Q.avg (selfCost Q h S)) + √(Q.avg (variety Q h S)) :=
  lift_avg Q (budget_cap Q h S) (self_nn' Q h S) (variety_nn Q h S)

/-- Split the mean prompt loss at a fixed parameter into three costs (eq:blockloss). -/
lemma cost_point (u : ℝ) :
    Flow.readings S (fun P => loss S (sample Q h P u)) ≤
      intra Q h S u + variety Q h S u + budget Q h S u := by
  have e := (Pts).mono fun x => loss_mix S (S.lines x) (fun l => sample Q h (S.P x l) u)
    (fun l => (sample_pos Q h _ u).posSemidef.isHermitian.eq)
  rw [Draw.add] at e
  rw [add_assoc]
  exact e.trans (add_le_add le_rfl (loss_mix S (Pts) (atX Q h S u)
    (fun x => (bary_nn Q h (S.lines x) (S.P x) u).posSemidef.isHermitian.eq)))

/-- Bound total integrated loss by the two variances and loss at the overall mean (eq:blockloss). -/
theorem cost_bound :
    average Q h S ≤ Q.avg (intra Q h S) + Q.avg (variety Q h S) + Q.avg (budget Q h S) := by
  have e := Grid.mono Q.toGrid (cost_point Q h S)
  simp only [Flow.readings,Grid.add,Grid.draw] at e
  exact e

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex, variation between points by incidence. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
open Real Curve
variable (c : Chart F)

/-- Embedded image array on incident point and line pairs (sec:flow). -/
def observed (u : ℝ) (x : Point F) (w : Line F) := sample Q h (S.P x w) u
variable (l : S.lines = through c)
include l

/-- Identify the prompt change with between-point variance (sec:flow). -/
lemma change_eq (u : ℝ) : Prompt.change c (observed Q h S u) = variety Q h S u := by
  unfold variety atX barycenter
  rw [l]
  rfl

/-- Identify conditional point loss with within-point variance (sec:flow). -/
lemma points_eq (u : ℝ) : Prompt.pointLoss c (observed Q h S u) = intra Q h S u := by
  simp only [intra,l]
  rfl
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the integrated incidence estimate to the image array (sec:flow). -/
lemma overall :
    √(Q.avg (variety Q h S)) ≤
      √(Q.avg (fun u => Prompt.lineLoss c (observed Q h S u))) +
      √(W.s₀ * (Q.avg (variety Q h S) + Q.avg (intra Q h S))) := by
  have g := lift_avg Q (fun u => Prompt.motion c (observed Q h S u) q)
    (fun _ => Prompt.lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (Prompt.change_nn _ _) (Prompt.points_nn _ _)))
  simpa only [change_eq Q h S c l,points_eq Q h S c l,Grid.mul,Grid.add] using g

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex. Two parameters of one prompt, with the factor two from eq:embed. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
open Real Curve
variable (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable [DecidableEq F] (e₀ : Geometry F) (N : Instruments F ι)
local notation "S₁" => (scan e₀ N)
variable (l : e₀.lines = through c) (r : Prompt.Rare c e₀) (k : Book Q h (scan e₀ N))
include l r k

/-- Charge the line variance to twice the collision fraction times the energy (eq:embed). -/
lemma line_energy :
    Q.avg (fun u => Prompt.lineLoss c (observed Q h S₁ u)) ≤ 2*(Grove.h * energy S₁ H) := by
  rw [energy_off S₁ h.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale,← Draw.scale]
  unfold Prompt.lineLoss
  rw [Grid.draw]
  apply (Lns).mono
  intro w
  let f t := e₀.scalar (point c w t)
  exact line_bound' Q h (N.line w) (Par) f (r w) fun i j =>
    k.pair (point c w i) w (point c w j) w

/-- Control variation between points by energy and within-point variance (eq:embed). -/
theorem motion [CharP F 2] (q : Fintype.card F = 2^18) :
    √(Q.avg (variety Q h S₁)) ≤ √(2*(Grove.h * energy S₁ H)) +
      √(W.s₀ * (Q.avg (variety Q h S₁) + Q.avg (intra Q h S₁))) :=
  (overall Q h S₁ c l q).trans (add_le_add
    (sqrt_le_sqrt (line_energy Q h c e₀ N l r k)) le_rfl)

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end
