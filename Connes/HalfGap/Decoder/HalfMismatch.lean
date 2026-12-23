import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costdecode.tex eq:cutoff. Both exclusive outcomes
cost at most the actual disagreement, while the difference costs twice. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable (e)

/-- Mismatch with the first measurement averaged over private lines (eq:cutoff). -/
def half (x : Point F) (w : Line F) :=
  N₂ v - ∑ i, pair v (((S₁).M x).E i) (((S₂).P x w).E i)

/-- Averaging the one-sided comparison recovers ordinary disagreement (eq:cutoff). -/
theorem half_total :
    (Pts).E (fun z => (e.lines z).E (half v e M N z)) = e.rawP M N v := by
  rw [← primary_score,mainLoss,ordinary,sub_mulVec,one_mulVec,ip_sub_r,ip_self,valueOp,m_ip]
  have p (x : Point F) (i : F) :
      pair v (((S₁).M x).E i) (((S₂).M x).E i) =
      (e.lines x).E (fun w => pair v (((S₁).M x).E i) (((S₂).P x w).E i)) := by
    rw [Scan.M,Scan.M,Leakage.avg,Leakage.avg,pair_mix_r]; rfl
  unfold half
  simp only [Draw.sub,Draw.const,sum_mulVec,ip_sum_r,primary,Actor.mean_op,
    apart_pair,p,Draw.sum]
variable (D : POVM F ι) (Q : Projectors F κ)

/-- Difference of the two lifted actions on the vector (eq:cutoff). -/
def difference (X : Op ι) (Y : Op κ) := (AL).op X *ᵥ v - (BR).op Y *ᵥ v

omit [Field F] [DecidableEq F] in
/-- Total squared difference costs at most twice the mismatch (eq:cutoff). -/
lemma joint : weightAll D Q (difference v) ≤ 2*total v D Q := by
  rw [two_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (first v D Q) (second v D Q))
  rw [weightAll,weightAll,weightAll,← sum_add_distrib]
  exact sum_congr rfl fun i _ => separated v _ _ (HS.orth Q i)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Each scalar branch of
D−Y' uses the same grouped stack, the same point and the actual PVM. -/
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
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable (Z : Op ι → Op κ → ι × κ → ℂ)

/-- Apply a single exclusive comparison branch with a local label weight (eq:cutoff). -/
def branch (c : Chart F) (a : A) (w : Line F) (t : F) :=
  let x := point c w t
  weight (Z (((S₁).M x).E (f a x)) (((S₂).P x w).E (f a x))) (m.U a)

include d in
/-- Transfer an outcome sum bound to the stack indexed by labels (eq:cutoff). -/
lemma budget_branch (r : ℝ)
    (b : ∀ (D : POVM F ι) (Q : Projectors F κ), weightAll D Q Z ≤ r * total v D Q) :
    ∑ a, Cloud.size₂ (branch M N m Z c a) ≤ r * e.rawP M N v := by
  rw [← half_total,d.lines,through_E,← Draw.scale]
  simp only [Cloud.size₂,← Draw.sum,← Draw.scale]
  refine Draw.mono _ fun w => Draw.mono _ fun t => ?_
  let x := point c w t
  let D := (S₁).M x
  let Q := (S₂).P x w
  exact (drop m (fun i => Z (D.E i) (Q.E i)) (fun a => f a x)).trans (b D Q)

include d in
/-- Ordinary disagreement pays for the left branch (eq:cutoff). -/
lemma branch_L :
    ∑ a, Cloud.size₂ (branch M N m (onlyL v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyL v) 1 (fun D Q => by rw [one_mul]; exact first v D Q)).trans_eq
    (one_mul _)

include d in
/-- Ordinary disagreement pays for the right branch (eq:cutoff). -/
lemma branch_R :
    ∑ a, Cloud.size₂ (branch M N m (onlyR v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyR v) 1 (fun D Q => by rw [one_mul]; exact second v D Q)).trans_eq
    (one_mul _)

/-- The right branch is supported on the matching outcome (eq:cutoff). -/
lemma branch_fixed (a : A) (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t *ᵥ branch M N m (onlyR v) c a w t =
      branch M N m (onlyR v) c a w t := by
  rw [Design.single]
  unfold branch
  dsimp only
  rw [swap_weight,stays _ _ _ (HS.orth _ _)]

/-- The two branches sum to the local array minus the remote response (eq:cutoff). -/
lemma branch_sum (a : A) (w : Line F) (t : F) :
    localArray v M m a (point c w t) = branch M N m (onlyL v) c a w t +
      branch M N m (onlyR v) c a w t + (d.screen ι N a).response (weight v (m.U a)) w t := by
  simp only [branch,Cloud.response,Gate.sampled,Design.single,swap_weight]
  simp only [weight,
    ← mulVec_add,product_split,sub_add_cancel]
  rfl

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Sum over all successful
labels with the correct multiplicity for each of the three terms. -/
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
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₂" => (scan e N)
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Squared distance from the local prediction to the remote sampled response (eq:cutoff). -/
def apartCost (a : A) :=
  dist c (localArray v M m a) ((d.screen ι N a).response (weight v (m.U a)))

/-- Sum the distances at cost twice the ordinary disagreement (eq:cutoff). -/
lemma apart_sum :
    ∑ a, apartCost v d M N m a ≤ 2 * e.rawP M N v := by
  refine le_trans (le_of_eq ?_) (budget_branch v d M N m (difference v) 2 (joint v))
  simp only [apartCost,dist,Cloud.size₂,Cloud.response,Gate.sampled,
    Design.single,swap_weight]
  simp only [localArray,branch,difference,Aat,weight,Matrix.mulVec_sub]
variable [CharP F 2] (q : Fintype.card F = 2^18)
include d q

/-- Apply the line cutoff to the two exclusive stacks (eq:cutoff). -/
lemma stack_cutoff :
    √loss ≤ √(e.rawP M N v)+√h*√(e.rawP M N v)+ratio*√(2*e.rawP M N v) +
      cutoffA*fullD := by
  have p := Costs.bound (fun a => Cloud.size_nn _) (branch_L v d M N m)
  have r := Costs.bound (fun a => Cloud.size_nn _) (branch_R v d M N m)
  have g := Costs.bound (fun a => dist_nn _ _ _) (apart_sum v d M N m)
  have s : Costs (fun a => √(miss v d N m.U a)) fullD :=
    (Costs.root (miss_nn v d N m.U)).trans (transfer v d M N m)
  have k : 0 ≤ cutoffA := add_nonneg h_pos.le edge_nn
  conv_lhs => rw [← actual_bad v d M N m]
  refine (((p.plus (r.scale (sqrt_nonneg _))).plus
    (g.scale ratio_nn)).plus (s.scale k)).cover (miss_nn v d N m.E) fun a => ?_
  have b := (d.screen ι N a).cutoff c (weight v (m.U a)) (localArray v M m a)
    (branch M N m (onlyL v) c a) (branch M N m (onlyR v) c a)
    (branch_sum v d M N m a) (branch_fixed v d M N m a) q
  rw [local_mean] at b
  exact b

/-- Obtain the one-sided estimate with the chosen line constants (eq:cutoff). -/
theorem one_cutoff :
    √loss ≤ √2*W.lineCut*√(e.rawP M N v) + W.cutoff*fullD := by
  refine (stack_cutoff v d M N m q).trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right cutoff_cap (by positivity)))
  change _ = √2*((1+√h)/√2 + ratio)*√(e.rawP M N v)
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_add,mul_div_cancel₀ _ (by positivity)]
  ring

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Physical success estimate
for both orientations and every unnormalized strategy vector. -/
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
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Combine the two cutoff estimates for arbitrary unnormalized strategy vectors (eq:cutoff). -/
theorem cutoff :
    (1-W.cutoff)*√(err₂ v m n) ≤
    √2*W.lineCut*√(e.rawP M N v)+W.cutoff*√(fail₂ v m n) := by
  let p := √2*W.lineCut*√(e.rawP M N v)
  have hp : 0 ≤ p := by unfold p W.lineCut; positivity
  have a := one_cutoff v d M N m q
  have b := one_cutoff (reverse v) d N M n q
  rw [turnP] at b
  have g := combine_two (sq_nonneg p) (sq_nonneg p)
    (bad_pos v m (S₂)) (bad_pos (reverse v) n (S₁))
    (pair_nn v m.failure_pos zero_le_one) (pair_nn (reverse v) n.failure_pos zero_le_one)
    W.cutoff_range.1.le (by rw [sqrt_sq hp]; exact a) (by rw [sqrt_sq hp]; exact b)
  rw [show (p^2+p^2)/2 = p^2 by ring,sqrt_sq hp,flip_pair] at g
  exact g

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex. Isolate only the physical
failure price for the explicit optimal decoder, now that cutoff holds. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Codes
variable [Field F] [DecidableEq F] (s : Fin 17 ↪ F) (b : Bundle F)
local notation "E₀" => (b.geometry s)

/-- Physical failure cost for the optimizer with a half-score fallback (sec:scaleprice). -/
def Priced : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Instruments F ι) (N : Instruments F κ)
    (m : Player (scan (E₀) M) (report s)) (n : Player (scan (E₀) N) (report s))
    (v : ι × κ → ℂ),
    fail₂ v m n ≤ W.wp*(E₀).rawP M N v + W.wj*(E₀).rawJ M N v

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex, costenergy.tex eq:resenergy.
Compress on Bob before taking Alice's partial trace. -/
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
open Decoder
variable (v : ι × κ → ℂ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)

/-- Alice's reduced density after weighting the other side by W (eq:resenergy). -/
def residual := weightedState v n.W

omit [DecidableEq ι] in
/-- The residual state is positive (eq:resenergy). -/
lemma residual_pos : 0 ≤ residual v n :=
  (n.W_pos.posSemidef.transpose.mul_mul_conjTranspose_same (rect v)).nonneg

omit [DecidableEq ι] in
/-- The residual state is bounded by the original density (eq:resenergy). -/
lemma residual_le : residual v n ≤ density v := by
  simpa only [weightedState,transpose_one,Matrix.mul_one,density,residual] using
    weighted_mono v n.W_le

/-- Mass of the residual state equals the opposite residual pairing (eq:resenergy). -/
lemma residual_mass : tr (residual v n) = pair v 1 n.W := by
  simpa only [Matrix.one_mul] using weighted_trace v (1:Op ι) n.W

omit [Fintype ι] [DecidableEq ι] in
/-- Factor the residual state using the square root of the opposite residual (eq:resenergy). -/
lemma residual_gram :
    let T := rect v * (root n.W_pos)ᵀ
    T*Tᴴ = residual v n := by
  dsimp only
  have e : (root n.W_pos)ᵀᴴ = (root n.W_pos)ᵀ :=
    congrArg Matrix.transpose (root_star n.W_pos)
  rw [conjTranspose_mul,e,← Matrix.mul_assoc,Matrix.mul_assoc (rect v),
    ← transpose_mul,root_sq]
  rfl

/-- Average the two residual masses to recover the mean residual (eq:resenergy). -/
theorem residual_average :
    (tr (residual v n) + tr (residual (reverse v) m))/2 = res₂ v m n := by
  rw [residual_mass,residual_mass,flip_pair,res₂,add_comm]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex eq:mr and costweighted.tex eq:finalbatch.
Decrease both marginals before separating the survival charges. -/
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
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
open Fee Hash

/-- Weighting by the opposite residual can only reduce the average variance (eq:mr). -/
lemma vW_le : vW v M N m n ≤ vBar v e M N := by
  have a := pair_le_l v m.W_le (Player.primary_pos (S₂))
  have b := pair_le_r v (Player.primary_pos (S₁)) n.W_le
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [vBar,l,r,vW]
  linarith only [a,b]

/-- Recover the residual variance term from the two reduced states (eq:mr). -/
theorem input_average :
    (tr (V₁*residual v n) + tr (V₂*residual (reverse v) m))/2 = vW v M N m n := by
  rw [residual,residual,weighted_trace,weighted_trace,flip_pair,vW,add_comm]

/-- Evaluate an operator on the propagated residual state (eq:mr). -/
def post (X : Op ι) := tr (X*tau (S₁) (residual v n))

/-- Bound propagated residual leakage and variance by their full-state costs (eq:mr). -/
theorem post_le :
    post v M N n (lossOp (S₁)) + Fee.d*post v M N n V₁ ≤
      midM v (S₁) + Fee.d*midV v (S₁) := by
  unfold post midM midV
  rw [← spent_trace,← spent_trace]
  exact bound_right (residual_le v n) (D_pos _ _ (spent_pos _))

/-- Average propagated residual variance over the two orientations (eq:mr). -/
def postC := (post v M N n V₁ + post (reverse v) N M m V₂)/2

/-- Average propagated residual leakage over the two orientations (eq:mr). -/
def postM := (post v M N n (lossOp (S₁)) + post (reverse v) N M m (lossOp (S₂)))/2

/-- Decrease the marginals in the combined leakage and variance price (eq:mr). -/
theorem decrease :
    postM v M N m n + Fee.d*postC v M N m n + credit*vW v M N m n ≤
      mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N := by
  unfold postM postC mBar cBar
  linarith only [post_le v M N n,post_le (reverse v) N M m,
    mul_le_mul_of_nonneg_left (vW_le v M N m n) prices.2.2.le]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex eq:credit. Expand Q_L as a sum of
losses of squares, with the same second point in the two summands. -/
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
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
variable (P : Projectors A ι)

/-- Average the defects over both points and the first private line (eq:credit). -/
def leaked :=
  mix (Pts).w fun x => mix (Pts).w fun y => mix (S.lines x).w fun r =>
    ∑ b, defectOp (S.P x r) ((S.M y).E b)

/-- Mean pinching defect is positive (eq:credit). -/
lemma leaked_pos : 0 ≤ leaked S := by
  unfold leaked
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y =>
    mix_nn (S.lines x).pos _ fun r => sum_nonneg fun b _ => ?_
  exact defect_pos _ _ (mean_star _ _ _)

/-- Split the original loss into the mean defect and pinched primary variance (eq:credit). -/
theorem loss_split : lossOp S = leaked S + D S C₁ := by
  simp only [lossOp,leakage_eq,m_add,leaked,D]
  congr 1
  refine m_cong _ fun x => ?_
  rw [m_flip]
  refine m_cong _ fun r => ?_
  simp only [Channel.variance,primary,← pinch_mix,m_sub,m_const,pinch_sub,pinch_one]

/-- The loss also covers the defect plus the mean channel applied to variance (eq:credit). -/
theorem loss_lower : leaked S + L S C₁ ≤ lossOp S := by
  rw [loss_split]
  exact add_le_add le_rfl (compare_channels S _ (Player.primary_pos _))

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Repeated mean
sandwiching, including the empty word. -/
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
variable [Nonempty F] (S : Scan F ι)
variable (j : ℕ) (X Y : Op ι)

/-- Iterate the mean measurement channel for a word of length j (eq:wordtransfer). -/
def repeatL := (L S)^[j] X

/-- Peel the outer step of an iterate (eq:wordtransfer). -/
lemma next : repeatL S (j+1) X = L S (repeatL S j X) :=
  Function.iterate_succ_apply' _ _ _

/-- Peel the inner step of an iterate (eq:wordtransfer). -/
lemma prev : repeatL S (j+1) X = repeatL S j (L S X) :=
  Function.iterate_succ_apply _ _ _

/-- The empty word leaves the input unchanged (eq:wordtransfer). -/
lemma rep_zero : repeatL S 0 X = X := rfl

/-- Repeated measurement preserves sums (eq:wordtransfer). -/
lemma rep_add : repeatL S j (X+Y) = repeatL S j X+repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_add]

/-- Repeated measurement preserves differences (eq:wordtransfer). -/
lemma rep_sub : repeatL S j (X-Y) = repeatL S j X-repeatL S j Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [next,next,next,ih,L_sub]

/-- Repeated measurement preserves positivity (eq:wordtransfer). -/
lemma rep_pos (h : 0 ≤ X) : 0 ≤ repeatL S j X := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next]; exact L_pos S _ ih

/-- Repeated measurement preserves order (eq:wordtransfer). -/
lemma rep_mono {X Y : Op ι} (h : X ≤ Y) : repeatL S j X ≤ repeatL S j Y := by
  induction j with
  | zero => exact h
  | succ j ih => rw [next,next]; exact L_mono S ih

/-- An iterate sends the identity below itself (eq:wordtransfer). -/
lemma rep_le : repeatL S j 1 ≤ 1 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [next]; exact (L_mono S ih).trans (L_upper _)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer and costgrove.tex.
Power bounds without strict positivity or a support hypothesis. -/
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
open BridgeLift
variable {X : Op ι} (h : 0 ≤ X) (k : X ≤ 1) (j : ℕ)
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
  (m : Player S f) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Every power of a prediction effect is Hermitian (eq:wordtransfer). -/
lemma power_herm : (M₀^j)ᴴ = M₀^j := by
  rw [conjTranspose_pow,(prediction_pos S f a).posSemidef.isHermitian.eq]

/-- Bound the residual between nonempty prediction powers by label failure (eq:wordtransfer). -/
theorem full_compression :
    M₀^(j+1)*m.W*M₀^(j+1) ≤ missLabel S f a := by
  have t := sandwich_le (m.compression a) (power_herm (S:=S) (f:=f) j a)
  refine le_trans ?_ (t.trans (power_sandwich (prediction_pos S f a) (prediction_cap S f a) j))
  rw [pow_succ]
  conv_lhs => rhs; rw [← pow_succ,pow_succ']
  simp only [Matrix.mul_assoc,le_refl]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Agreement is the
common cross term of words in opposite orders. -/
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
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

/-- Single-step agreement on the actual product space (eq:wordtransfer). -/
def K := valueOp ((AL).reader T) (primary ((BR).reader H))

/-- The joint agreement operator is positive (eq:wordtransfer). -/
lemma K_pos : 0 ≤ K T H := main_pos _ _ (Actor.opposed _ _ _ _ Actor.apart)

/-- Expand joint agreement by point and letter (eq:wordtransfer). -/
lemma K_eq :
    K T H = mix (Pts).w (fun z => ∑ a, (AL).op (aP z a) * (BR).op (bP z a)) := by
  simp only [K,valueOp,Actor.mean_op,primary]

/-- A left action alone pairs with identity on the right (eq:wordtransfer). -/
lemma bare_left (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = pair v X 1 := rfl

/-- Transfer a right factor to its Gram operator in the pairing (eq:wordtransfer). -/
lemma right_factor (X : Op ι) (Y : Op κ) :
    pair ((BR).op Y *ᵥ v) X 1 = pair v X (Yᴴ*Y) := by
  change pair (((1:Op ι) ⊗ₖ Y) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

/-- Transfer a Hermitian left factor into a sandwich in the pairing (eq:wordtransfer). -/
lemma left_factor (X D : Op ι) (h : Dᴴ = D) :
    pair ((AL).op D *ᵥ v) X 1 = pair v (D*X*D) 1 := by
  change pair ((D ⊗ₖ (1:Op κ)) *ᵥ v) _ _ = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.one_mul,h]

/-- Prove the two-vector cross term bound for the empty word (eq:wordtransfer). -/
lemma at_zero {X : Op ι} (p : 0 ≤ X) (Y : Op κ) :
    2*ip U (((BR).op Y * (AL).op X) *ᵥ V) ≤ pair U X 1 + pair V X (Yᴴ*Y) := by
  let w := (BR).op Y *ᵥ V
  have a := ip_pos ((AL).positive p) (U-w)
  have e : ip w ((AL).op X *ᵥ U) = ip U ((AL).op X *ᵥ w) := by
    rw [ip_sym,ip_adj,((AL).positive p).posSemidef.isHermitian.eq]
  rw [mulVec_sub,ip_sub_l,ip_sub_r,ip_sub_r,e,bare_left,bare_left,right_factor] at a
  rw [← (Actor.apart X Y).eq,← mulVec_mulVec]
  linarith only [a]

end Grove
end MIPStar.GapFormal.Dim17
end
