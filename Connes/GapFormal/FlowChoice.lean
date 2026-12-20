import Connes.GapFormal.FlowSum

/-! costflow.tex eq:variational. Optimize on a compact set of
positive matrices and common auxiliary actions. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (T X : Op ι) (V : Action F ι)

/-- Label discrepancies, before averaging the squared norms (eq:variational). -/
def errorAt (x : Point F) (l : Line F) (i : F) :=
  letter S x l i * X - X * V x i

/-- The common-action cost at a specified feasible choice (eq:variational). -/
def effort := sumE S (fun x l i => sqF (errorAt S X V x l i))/2

/-- Trace reward minus the common action penalty (eq:variational). -/
def payoff := tr ((1-T)*(X*Xᴴ)) - lam*effort S X V

/-- The mean squared discrepancy cost is nonnegative (eq:variational). -/
lemma effort_nn : 0 ≤ effort S X V :=
  div_nonneg (sum_pos S fun _ _ _ => sqF_nn _) (by norm_num)

/-- The zero input has zero payoff (eq:variational). -/
lemma zero_payoff : payoff S T 0 V = 0 := by
  simp [payoff,effort,sumE,errorAt,sqF,dot,tr,Draw.const]

/-- Effort is quadratic under real scaling (eq:variational). -/
lemma effort_scale (r : ℝ) : effort S (r • X) V = r^2*effort S X V := by
  simp only [effort,errorAt,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Block.sq_scale,
    sumE,← Finset.mul_sum,Draw.scale]
  ring

/-- Payoff is quadratic under real scaling (eq:variational). -/
lemma payoff_scale (r : ℝ) : payoff S T (r • X) V = r^2*payoff S T X V := by
  rw [payoff,payoff,effort_scale,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,tr_smul,tr_smul]
  ring

/-- Effort varies continuously in the input and auxiliary action (eq:variational). -/
lemma cont_effort :
    Continuous (fun z : Op ι × Action F ι => effort S z.1 z.2) := by
  unfold effort sumE Draw.E sqF dot errorAt
  apply Continuous.div_const
  apply continuous_finset_sum
  intro x _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro l _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro i _
  apply cont_trace.comp
  fun_prop

/-- Joint continuity of the payoff (eq:variational). -/
lemma cont_payoff :
    Continuous (fun z : Op ι × Action F ι => payoff S T z.1 z.2) := by
  apply Continuous.sub _ (continuous_const.mul (cont_effort S))
  apply cont_trace.comp
  fun_prop

/-- A joint maximum with the trace bounded above by one (eq:variational). -/
structure Choice (B : Op ι) (V : Action F ι) : Prop where
  pos : 0 ≤ B
  mass : tr B ≤ 1
  valid : Valid V
  best : ∀ Y : Op ι, 0 ≤ Y → tr Y ≤ 1 → ∀ W, Valid W →
    payoff S T Y W ≤ payoff S T B V

/-- Select a maximizing positive matrix and auxiliary action on the compact domain
(eq:variational). -/
theorem choose : ∃ B V, Choice S T B V := by
  have c := (compact_mass (ι := ι) 1).prod (compact_actions (F := F) (ι := ι))
  have n : {Y : Op ι | 0 ≤ Y ∧ tr Y ≤ 1}.Nonempty := ⟨0,le_rfl,by simp [tr]⟩
  obtain ⟨⟨B,W⟩,g,m⟩ := c.exists_isMaxOn
    (n.prod (show {Y : Action F ι | Valid Y}.Nonempty from ⟨0,zero_valid⟩))
    (cont_payoff S T).continuousOn
  exact ⟨B,W,g.1.1,g.1.2,g.2,fun Y p q U v => m (a := (Y,U)) ⟨⟨p,q⟩,v⟩⟩

#print axioms choose
#print axioms payoff_scale
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
