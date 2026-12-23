import Connes.HalfGap.Base
import Connes.HalfGap.Game.Arrange
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.Lifts
import Connes.HalfGap.Game.LinePayment
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.LoomSite
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.RankCost
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Six
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.SlotBits
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Game.Unused
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RawStop
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.WideCoarse

/-! Raw cutoff estimate using the two exclusive point branches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)
namespace Cloud
variable (s : Slots e L T) (d : Cloud L T B ι) (u : ι → ℂ)
variable (D : Point F → ι → ℂ) (U V : L → T → ι → ℂ)

/-- Mean squared size of a line and parameter array (eq:cutoff). -/
def size₂ := (Lns).E fun w => (Par).E fun t => N₂ (U w t)

/-- Mean mismatch on the line averages of a point function (eq:cutoff). -/
def projected := (Lns).E fun w => (d.gate w).bad (s.along D w)

omit [DecidableEq ι] in
/-- Mean squared size is nonnegative (eq:cutoff). -/
lemma size_nn : 0 ≤ size₂ U := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Pass from the overall mean to line means at the cost of their variation (eq:cutoff). -/
lemma cost_project :
    √(d.cost ((Pts).mean D)) ≤ √(d.projected s D) + √(var (Lns) (s.along D)) := by
  have k := (Lns).lift_add
    (fun w => (d.gate w).bad_move ((Pts).mean D) (s.along D w))
    (fun w => (d.gate w).bad_nn _) (fun _ => sq_nonnegative _)
  have e : (Lns).E (fun w => N₂ ((Pts).mean D - s.along D w)) =
      var (Lns) (s.along D) := by
    simp only [Stack.flip_sub ((Pts).mean D)]
    change (Lns).spread (s.along D) _ = _
    rw [Draw.spread_eq,s.along_mean,ip_self,var,s.along_mean]
    ring
  rwa [e] at k
variable (splitD : ∀ w t, D (s.atPt w t) = U w t + V w t + d.response u w t)
  (k : ∀ w t, (d.gate w).test t *ᵥ V w t = V w t)
include splitD k

/-- Average the line cutoff estimate over all lines (eq:cutoff). -/
lemma projection :
    √(d.projected s D) ≤ √(size₂ U)+√err*√(size₂ V)+err*√(d.cost u) := by
  have a := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (U w t)))
  have b := Draw.Pays.root (Lns)
    (fun w => (Par).nn (fun t => sq_nonnegative (V w t)))
  have f := Draw.Pays.root (Lns) (fun w => (d.gate w).bad_nn u)
  refine ((a.add (b.scale (sqrt_nonneg err))).add (f.scale err_pos.le)).covers
    (fun w => (d.gate w).bad_nn _) (fun w => ?_)
  have l := (d.gate w).cutoff u (U w) (V w) (k w)
  rw [d.uniform] at l
  simp only [Slots.along,splitD,response]
  exact l

/-- Use the raw incidence motion in the cutoff estimate. -/
theorem cutoff :
    √(d.cost ((Pts).mean D)) ≤ √(size₂ U)+√err*√(size₂ V)+
      ratio*√(Slots.distance s D (d.response u)) + (err + ratio*√err)*√(d.cost u) := by
  have b := (s.point_motion D (d.response u)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sqrt_le_sqrt (d.inside u))) ratio_nn)
  rw [sqrt_mul err_pos.le] at b
  exact (d.cost_project s D).trans ((add_le_add
    (d.projection s u D U V splitD k) b).trans_eq (by ring))

end Cloud
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Raw cutoff estimate using the two exclusive point branches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
variable (v : ι × κ → ℂ)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
variable (Z : Op ι → Op κ → ι × κ → ℂ)

/-- Apply a single exclusive comparison branch with a local label weight (eq:cutoff). -/
def branch (s : Slots e L T) (a : A) (w : L) (t : T) :=
  let x := s.atPt w t
  weight (Z (((S₁).M x).E (f a x)) (((S₂).P x (s.prompt w t)).E (f a x))) (m.U a)

/-- Transfer an outcome sum bound to the stack indexed by labels (eq:cutoff). -/
lemma budget_branch (r : ℝ)
    (b : ∀ (D : POVM F ι) (Q : Projectors F κ), weightAll D Q Z ≤ r * total v D Q) :
    ∑ a, Cloud.size₂ (branch M N m Z s a) ≤ r * e.rawP M N v := by
  rw [← half_total,s.incidence,← Draw.scale]
  simp only [Cloud.size₂,← Draw.sum,← Draw.scale]
  refine Draw.mono _ fun w => Draw.mono _ fun t => ?_
  let x := s.atPt w t
  let D := (S₁).M x
  let Q := (S₂).P x (s.prompt w t)
  exact (drop m (fun i => Z (D.E i) (Q.E i)) (fun a => f a x)).trans (b D Q)

/-- Ordinary disagreement pays for the left branch (eq:cutoff). -/
lemma branch_L :
    ∑ a, Cloud.size₂ (branch M N m (onlyL v) s a) ≤ e.rawP M N v :=
  (budget_branch (s:=s) v M N m (onlyL v) 1
    (fun D Q => by rw [one_mul]; exact first v D Q)).trans_eq
    (one_mul _)

/-- Ordinary disagreement pays for the right branch (eq:cutoff). -/
lemma branch_R :
    ∑ a, Cloud.size₂ (branch M N m (onlyR v) s a) ≤ e.rawP M N v :=
  (budget_branch (s:=s) v M N m (onlyR v) 1
    (fun D Q => by rw [one_mul]; exact second v D Q)).trans_eq
    (one_mul _)

/-- The right branch is supported on the matching outcome (eq:cutoff). -/
lemma branch_fixed (a : A) (w : L) (t : T) :
    ((d.rawScreen ι a).gate w).test t *ᵥ branch M N m (onlyR v) s a w t =
      branch M N m (onlyR v) s a w t := by
  rw [Review.rawSingle]
  unfold branch
  dsimp only
  rw [swap_weight,stays _ _ _ (HS.orth _ _)]

/-- The two branches sum to the local array minus the remote response (eq:cutoff). -/
lemma branch_sum (a : A) (w : L) (t : T) :
    localArray v M m a (s.atPt w t) = branch M N m (onlyL v) s a w t +
      branch M N m (onlyR v) s a w t + (d.rawScreen ι a).response (weight v (m.U a)) w t := by
  simp only [branch,Cloud.response,Gate.sampled,Review.rawSingle,swap_weight]
  simp only [weight,
    ← mulVec_add,product_split,sub_add_cancel]
  rfl

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Raw cutoff estimate using the two exclusive point branches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
variable (v : ι × κ → ℂ)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₂" => (scan e N)
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Squared distance from the local prediction to the remote sampled response (eq:cutoff). -/
def apartCost (a : A) :=
  Slots.distance s (localArray v M m a) ((d.rawScreen ι a).response (weight v (m.U a)))

/-- Sum the distances at cost twice the ordinary disagreement (eq:cutoff). -/
lemma apart_sum :
    ∑ a, apartCost v M N d m a ≤ 2 * e.rawP M N v := by
  refine le_trans (le_of_eq ?_) (budget_branch (s:=s) v M N m (difference v) 2 (joint v))
  simp only [apartCost,Slots.distance,Cloud.size₂,Cloud.response,Gate.sampled,
    Review.rawSingle,swap_weight]
  simp only [localArray,branch,difference,Aat,weight,Matrix.mulVec_sub]
include d

/-- Apply the line cutoff to the two exclusive stacks (eq:cutoff). -/
lemma stack_cutoff :
    √loss ≤ √(e.rawP M N v)+√err*√(e.rawP M N v)+ratio*√(2*e.rawP M N v) +
      (err+ratio*√err)*fullD := by
  have p := Costs.bound (fun a => Cloud.size_nn _) (branch_L (s:=s) v M N m)
  have r := Costs.bound (fun a => Cloud.size_nn _) (branch_R (s:=s) v M N m)
  have g := Costs.bound (fun a => Slots.dist_nn _ _ _) (apart_sum v M N d m)
  have val : Costs (fun a => √(miss v N d m.U a)) fullD :=
    (Costs.root (miss_nn v N d m.U)).trans (active_transfer v M N d m)
  have k : 0 ≤ (err+ratio*√err) := add_nonneg err_pos.le tipEdge_nn
  conv_lhs => rw [← actual_bad v M N d m]
  refine (((p.plus (r.scale (sqrt_nonneg _))).plus
    (g.scale ratio_nn)).plus (val.scale k)).cover (miss_nn v N d m.E) fun a => ?_
  have b := (d.rawScreen ι a).cutoff s (weight v (m.U a)) (localArray v M m a)
    (branch M N m (onlyL v) s a) (branch M N m (onlyR v) s a)
    (branch_sum v M N d m a) (branch_fixed v M N d m a)
  rw [local_mean] at b
  exact b

/-- Explicit raw cutoff with the ordinary incidence ratio rounded upward. -/
theorem one_cutoff :
    √loss ≤ 1.055*√(e.rawP M N v) + 0.0022*fullD := by
  have g : √err ≤ 0.0425 := by rw [sqrt_le_iff]; norm_num [err]
  have h : ratio ≤ 0.0081 := by unfold ratio; rw [sqrt_le_iff]; norm_num [W.s₀]
  have k : √(2:ℝ) ≤ 1.415 := by rw [sqrt_le_iff]; norm_num
  have f : err+ratio*√err ≤ 0.0022 := by
    have i := mul_le_mul h g (sqrt_nonneg _) (by norm_num)
    unfold err at *
    linarith only [i]
  refine (stack_cutoff v M N d m).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_right f (by positivity)))
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),← mul_assoc]
  have j := mul_le_mul h k (sqrt_nonneg _) (by norm_num)
  have b := sqrt_nonneg (e.rawP M N v)
  linarith only [b,mul_le_mul_of_nonneg_right j b,mul_le_mul_of_nonneg_right g b]

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Raw cutoff estimate using the two exclusive point branches. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
variable (v : ι × κ → ℂ)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)

include d in
/-- Combine the two orientations with a common feedback slope (eq:largeractive). -/
theorem sharp_active (a : Review s M f B) :
    (1-slope)*√(err₂ v m n) ≤
      √(2*e.rawP M N v-2*vW v M N m n) + slope*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) tip_nn
    (one_active v M N d m) (one_active (reverse v) N M a n)
  rw [active_split,flip_pair] at g
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left tip_cap _) (sqrt_nonneg _)).trans
    (g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right tip_cap (sqrt_nonneg _))))

include d in
/-- Pay the larger prediction errors using the exclusive branch cutoff. -/
theorem sharp_cutoff (a : Review s M f B) :
    (1-0.0022)*√(err₂ v m n) ≤ 1.055*√(e.rawP M N v)+0.0022*√(fail₂ v m n) := by
  let p := 1.055*√(e.rawP M N v)
  have hp : 0 ≤ p := by unfold p; positivity
  have x := one_cutoff v M N d m
  have y := one_cutoff (reverse v) N M a n
  rw [turnP] at y
  have g := combine_two (sq_nonneg p) (sq_nonneg p)
    (bad_pos v m (S₂)) (bad_pos (reverse v) n (S₁))
    (pair_nn v m.failure_pos zero_le_one) (pair_nn (reverse v) n.failure_pos zero_le_one)
    (by norm_num : (0:ℝ) ≤ 0.0022) (by rw [sqrt_sq hp]; exact x) (by rw [sqrt_sq hp]; exact y)
  rw [show (p^2+p^2)/2 = p^2 by ring,sqrt_sq hp,flip_pair] at g
  exact g

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costfirst.tex. Average the two square-root inputs and use the single test for P and J. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator

section
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))

/-- The integrated bound, linear in the four traces. The argument X is the positive square root,
with no mass normalization required (sec:intermediate). -/
def Receipt : Prop :=
  ∀ X : Op ι, 0 ≤ X → Paid (tr (X*X)) (tr (C₁*(X*X))) (energy S X)
    (tr (chargeOp m*Channel.tau S (X*X)))

/-- Average the raw trace inequalities of both players (sec:intermediate). -/
lemma mean_charge {a b c d e f g h : ℝ} (p : Paid a b c d) (q : Paid e f g h) :
    Paid ((a+e)/2) ((b+f)/2) ((c+g)/2) ((d+h)/2) := by
  unfold Paid at *
  linarith only [p,q]

/-- Obtain the local trace comparison for a raw player (sec:intermediate). -/
theorem receipt (s : ScoreBound m) (w : Travel S) (j : Moves S) : Receipt m := by
  intro Y l
  simpa only [pow_two] using integrated S (charge_pos m)
    (static_from_tests m s (funded S w)) (Raw.from_motion S j) l
end
open Decoder Real Hash
variable (v : ι × κ → ℂ)
variable [Field F] [DecidableEq F] {e : Geometry F} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)

/-- Average the two comparisons at the residual square roots (sec:intermediate). -/
theorem receipts (p : Receipt m) (q : Receipt n) :
    Paid (res₂ v m n) (vW v M N m n) (energy₂ v M N m n) (charged v M N m n) := by
  have a := mean_charge (p _ (base_pos v n)) (q _ (base_pos (reverse v) m))
  rw [base_sq,base_sq,residual_average,input_average] at a
  exact a

/-- Bound mean physical failure in the first game by the squared factor 16.4 (sec:intermediate). -/
theorem failure (a : Receipt m) (b : Receipt n)
    (u : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
      qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawP M N v))
    (z : (1-slope)*√(err₂ v m n) ≤ √(2*e.rawP M N v-2*vW v M N m n) +
      slope*√(fail₂ v m n))
    (f : (1-0.0022)*√(err₂ v m n) ≤ 1.055*√(e.rawP M N v)+0.0022*√(fail₂ v m n)) :
    fail₂ v m n ≤ 2*16.4^2*e.rawP M N v := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  have hw := nonneg_work v M N m n
  have hl := err_nn v M N m n
  have hx : 0 ≤ fail₂ v m n :=
    div_nonneg (add_nonneg (pair_nn _ m.failure_pos zero_le_one)
      (pair_nn _ zero_le_one n.failure_pos)) (by norm_num)
  exact bound hp (vW_nn v M N m n) hl hx hw (receipts v M N m n a b)
    (failure_price v m n) (charge_bound v M N m n u) (energy_price v M N m n) z f
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable {s : Slots e L T}

/-- Both inequalities hold on the same pair of measurements. -/
theorem estimates (a : Review s M f B) (b : Review s N f B)
    (g : ScoreBound m) (h : ScoreBound n) :
    fail₂ v m n ≤ 2*16.4^2*e.rawP M N v ∧
    (1-slope)*√(err₂ v m n) ≤ √(2*e.rawP M N v) + slope*√(fail₂ v m n) := by
  exact ⟨failure v M N m n (receipt m g a.travel a.moves)
    (receipt n h b.travel b.moves) (average v M N a.toProbe b.toProbe)
    (sharp_active v M N b m n a) (sharp_cutoff v M N b m n a),active_both v M N b m n a⟩

end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costfirst.tex sec:intermediate. A raw affine-line decoder for arbitrary strategies. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ) (M : Lines F → Projectors (Answer F) ι)
  (N : Lines F → Projectors (Answer F) κ)
namespace Chart
variable (c : Chart F E Z) [DecidableEq E]

include c in
/-- Construct both raw decoder measurements using a specified auxiliary chart (sec:intermediate). -/
theorem paired (q : Fintype.card F = 2^18) : HalfGap.Paired.Rated M N := by
  obtain ⟨m⟩ := exists_player (scan c.geometry (c.instruments M)) c.labels
  obtain ⟨n⟩ := exists_player (scan c.geometry (c.instruments N)) c.labels
  refine ⟨m.measurement,n.measurement,fun v => ?_⟩
  have k := Raw.Price.estimates v (c.instruments M) (c.instruments N) m n
    (c.review M q) (c.review N q) (c.paid M m q) (c.paid N n q)
  rw [c.actual_P] at k
  rw [actual_fail,c.actual_active]
  exact k
end Chart

/-- No pad cardinality, collision law, moment or operator estimate is assumed (sec:intermediate). -/
theorem paired (q : Fintype.card F = 2^18) : HalfGap.Paired.Rated M N := by
  obtain ⟨K,f,r,h⟩ := auxiliary
  letI := f
  letI := r
  have k : Fintype.card K = (Fintype.card F)^18 := by
    rw [h,q,← pow_mul]
  obtain ⟨c⟩ := chart k
  exact c.paired M N q

/-- Uniform first decoder for the paired game, including arbitrary ancillary dimensions. -/
theorem paired_bound (q : Fintype.card F = 2^18) : HalfGap.Paired.DecoderBound F :=
  fun _ _ _ _ _ _ R T => paired R T q

end MIPStar.GapFormal.ScalePrice.Wide
end

/-! Instantiate the 112-bit colored vertices
from the first game and its paired decoder. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Signal Power Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Codes SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Feed (Front Board Book)
open ScalePrice.Incidence (Pairing)
open Tableau (Alice)
open Wire (Sizes)
variable [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]

theorem ready (q : Fintype.card F = 2^18) :
    ∃ w : Front F, w.d = Cable.booth w.e ∧ w.Good := by
  obtain ⟨r⟩ := ScalePrice.First.root q
  obtain ⟨c⟩ := ScalePrice.First.checks
  obtain ⟨G⟩ := Incidence.Design.available (V:=Board F) q Feed.board
  let p := Pairing.ofBasis (Module.finBasis F (Board F))
  let e := ScalePrice.First.frame q
  let w : Front F := ⟨r,e,c,Cable.booth e,G,p⟩
  exact ⟨w,rfl,Paired.good w (ScalePrice.Wide.paired_bound q)⟩

omit [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F] in
theorem charts (q : Fintype.card F = 2^18) :
    ∃ (E : Fin 14 ↪ F) (s : Fin 17 ↪ F), s 0 = 0 ∧ Nonempty (Sites E s) := by
  obtain ⟨E⟩ : Nonempty (Fin 14 ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [q,Fintype.card_fin]; decide)
  obtain ⟨a⟩ : Nonempty (Fin 17 ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by rw [q,Fintype.card_fin]; decide)
  let s : Fin 17 ↪ F := a.trans (Equiv.subRight (a 0)).toEmbedding
  have t : s 0 = 0 := sub_self _
  exact ⟨E,s,t,chooseSites E s q t⟩
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem start (q : Fintype.card F = 2^18) (k : Fintype.card K = 128) :
    ∃ (E : Fin 14 ↪ F) (s : Fin 17 ↪ F) (D : Sites E s)
      (L : Link D (Quad K) (Book F K)), s 0 = 0 ∧ Sizes (Vertex K) F ∧
      Rare L.gate ∧ Screen L.V ∧ Twin L.V := by
  obtain ⟨w,r,h⟩ := ready q
  obtain ⟨E,s,z,⟨D⟩⟩ := charts q
  let j : K ≃ Alice := Fintype.equivOfCardEq (k.trans Tableau.sizeA.symm)
  obtain ⟨L,a,b,c⟩ := connected D w (letter j) (layout k) q k r h
  exact ⟨E,s,D,L,z,⟨vertex_size k,q⟩,a,b,c⟩
end MIPStar.GapFormal.HalfGap
end

/-! Rational key laws give actual trials with the required marginals. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.SumTest
open Wire Finset
open ScalePrice.SumTest (Degree)
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Codes Signal
open ScalePrice (FiniteOdds)
local notation "U" => Draw.uniform

structure BatchKit (F : Type) [Fintype F] where
  slots : Fin 12 ↪ F
  law : Draw BatchKey
  rational : FiniteOdds law
  hash : BatchKey → Fin 12 → F → Seven

namespace BatchKit
variable [Fintype F] (b : BatchKit F)

def kit (π : F → Boundary.Tag) (p : Boundary.Good π)
    (h : Index → Wire.Report F → Wire.Hash)
    (g : HS.Collision (U Index) h 0.0043983) : Kit F where
  batches := Curve.bunch F b.law
  simple := ((FiniteOdds.uniform _).product b.rational).map _
  atSlot := Curve.member b.slots
  compress z := b.hash z.2.2
  π := π
  good := p
  hash := h
  collision := g

def supplies [CharP F 2] (q : Fintype.card F = 2^18) : Kit F :=
  b.kit (Boundary.available q).choose (Boundary.available q).choose_spec
    (Lists.hashes q).choose (Lists.hashes q).choose_spec

lemma uniform (f : Point F → ℝ) :
    ((Curve.bunch F b.law).product (U (Fin 12))).E
      (fun z => f (Curve.member b.slots z.1 z.2)) = (U (Point F)).E f := by
  rw [Draw.product_E,Draw.flip]
  refine (Draw.cong _ fun i => ?_).trans (Draw.const _ _)
  simp only [Curve.bunch_E,Curve.member,Draw.const]
  exact Curve.one b.slots i f
end BatchKit

namespace Link
variable {W R : Type} [Fintype W] [Nonempty W] [Fintype F] [DecidableEq F]
    {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s} (L : Link D W R)

lemma rational (b : Kit F) : (L.plan b).menu.Rational :=
  (L.plan b).simple (fun _ => (FiniteOdds.uniform _).map _) b.simple

lemma valid [CharP F 2] (q : Fintype.card F = 2^18) (b : BatchKit F) :
    (L.plan (b.supplies q)).menu.Valid := by
  apply Protocol.valid
  intro f
  simp only [Protocol.packed,Protocol.usual,Draw.bind_E,Draw.map_E]
  exact b.uniform (fun z => (Curve.through (chart s) z).E f)
end Link
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! Apply the two inspection inequalities to the actual game. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap
open Finset Signal Power Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Codes SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Wire Menu Connes.Dinur.HalfGapRun
variable {W R : Type} [Fintype W] [Nonempty W] [Fintype R] [Fintype F] [DecidableEq F]
    [CharP F 2] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s}
    (L : Link D W R) (q : Fintype.card F = 2^18)

/-- The two direct inspection bounds may share a measurement price family. -/
def Measured (e : Protocol (Addr W) F) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → Image.Penalty),
    e.menu.Estimate e.verify strong0.nn p r0 a0 ∧ e.menu.Estimate e.verify strong1.nn p r1 a1

def Quoted (b : BatchKit F) : Prop :=
  ∀ {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} {D : Sites E s} {T U : Type}
    [Fintype T] [Nonempty T] [Fintype U] (B : Link D T U), Rare B.gate → Screen B.V →
      Measured (B.plan (b.supplies q))

theorem apply_quote (b : BatchKit F) (t : Quoted q b)
    (h : s 0 = 0) (x : Sizes (Addr W) F) (n : Rare L.gate) (f : Screen L.V) (a : Twin L.V) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  obtain ⟨J,_,p,u,v⟩ := t L n f
  let e := L.plan (b.supplies q)
  exact trial x (L.valid q b) (L.rational _) e.profile (e.compares e.menu)
    (L.mirrors _ q h a) e.stable u v

theorem from_quote [Algebra (ZMod 2) F] (b : BatchKit F) (t : Quoted q b) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  letI : Fintype (GaloisField 2 7) := Fintype.ofFinite _
  have k : Fintype.card (GaloisField 2 7) = 128 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]
    decide
  obtain ⟨E,s,D,L,h,x,n,f,a⟩ := start q k
  exact apply_quote L q b t h x n f a

end MIPStar.GapFormal.HalfGap
end
