import Connes.GapFormal.FlowPlayer

/-! costflow.tex eq:split and costwhole.tex. Use the least common
cost for each positive test, with a feasible witness at every test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 340000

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


/-- A feasible common action minimizes effort at each fixed input (eq:split). -/
theorem minimizer : ∃ W, Valid W ∧ ∀ V, Valid V → effort S X W ≤ effort S X V := by
  have c : Continuous (fun W : Action F ι => effort S X W) := by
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
  obtain ⟨W,w,h⟩ := compact_actions.exists_isMinOn ⟨0,zero_valid⟩ c.continuousOn
  exact ⟨W,w,fun _ v => h v⟩

/-- Choose a minimizing common action (eq:split). -/
def best := Classical.choose (minimizer S X)
/-- Least effort against a common action (eq:split). -/
def least := effort S X (best S X)

/-- The chosen minimizer is feasible (eq:split). -/
lemma best_valid : Valid (best S X) := (minimizer S X).choose_spec.1

/-- Least effort is bounded by every feasible effort (eq:split). -/
lemma least_le (v : Valid V) : least S X ≤ effort S X V := (minimizer S X).choose_spec.2 V v

variable (P : Projectors F ι)

/-- Restrict an input to one outcome block (eq:split). -/
def part (P : Projectors F ι) (X : Op ι) (i : F) := P.E i*X*P.E i

/-- Mean least effort for the whole pinching (eq:split). -/
def whole := readings S fun P => least S (pinch P X)
/-- Mean sum of least efforts for the separate blocks (eq:split). -/
def pieces := readings S fun P => ∑ i, least S (part P X i)
/-- Mean squared trace mass of outcomes summed over letters (eq:split). -/
def collision := readings S fun P => ∑ i, tr (P.E i*X)^2

omit [Nonempty F] in
/-- Each outcome block of a positive input is positive (eq:split). -/
lemma part_pos (b : 0 ≤ X) (i : F) : 0 ≤ part P X i :=
  self_nn b (orth P i).star

omit [Nonempty F] in
/-- The sum of the block squares is the square of the pinching (eq:split). -/
lemma part_sum : ∑ i, part P X i * part P X i = pinch P X * pinch P X := by
  rw [← pow_two,square_pinched]
  apply sum_congr rfl
  intro i _
  simp only [part,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (P.E i) (P.E i),P.proj]

omit [Nonempty F] in
/-- Compute the trace mass of a block using one projection (eq:split). -/
lemma part_mass (i : F) : tr (part P X i) = tr (P.E i*X) := by
  rw [part,cycle,P.proj]

#print axioms minimizer
#print axioms part_sum
#print axioms part_mass
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
