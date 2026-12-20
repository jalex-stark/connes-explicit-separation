import Connes.Dinur.BridgePath.Chord

/-!
Coarsen arbitrary PVM outcomes by a local readout. The readout can include
any subanswer, such as the pair of an old question string and its answer.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B S T ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B]

/-- Read off a single label from each fine answer. -/
def part [DecidableEq S] (P : Projectors A ι) (f : A → S) (s : S) : Op ι :=
  ∑ a, if f a = s then P.E a else 0

theorem part_mul [DecidableEq S] (P : Projectors A ι) (f : A → S) (s : S) (a : A) :
    part P f s * P.E a = if f a = s then P.E a else 0 := by
  classical
  rw [part, Matrix.sum_mul, Finset.sum_eq_single a]
  · split <;> simp [P.proj]
  · intro b _ h
    split <;> simp [proj_orthogonal P b a h]
  · simp

def group [Fintype S] [DecidableEq S] (P : Projectors A ι) (f : A → S) : Projectors S ι where
  E := part P f
  pos s := sum_nonneg fun a _ => by split; exact P.pos a; exact le_rfl
  sum := by
    unfold part
    rw [sum_comm]
    simpa using P.sum
  proj s := by
    change part P f s * (∑ a, if f a = s then P.E a else 0) = _
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split <;> simp_all only [part_mul, if_true, Matrix.mul_zero]

variable [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]

private theorem test_sum (t : Bool) (f : A → ℝ) :
    (if t then ∑ a, f a else 0) = ∑ a, if t then f a else 0 := by
  cases t <;> simp

theorem event_group_left (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (f : A → S) (test : S → B → Bool) :
    event v (group P f) Q test = event v P Q (fun a b => test (f a) b) := by
  simp only [event, group, part, pair_sum_l, test_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro s _ hs
    simp [Ne.symm hs, pair]
  · simp

theorem event_group_right (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (g : B → T) (test : A → T → Bool) :
    event v P (group Q g) test = event v P Q (fun a b => test a (g b)) := by
  simp only [event, group, part, pair_sum_r, test_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (g b)]
  · simp
  · intro t _ ht
    simp [Ne.symm ht, pair]
  · simp

theorem event_group (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (f : A → S) (g : B → T) (test : S → T → Bool) :
    event v (group P f) (group Q g) test = event v P Q (fun a b => test (f a) (g b)) := by
  rw [event_group_left, event_group_right]

theorem event_mono (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    {a b : A → B → Bool} (h : ∀ i j, a i j = true → b i j = true) :
    event v P Q a ≤ event v P Q b := by
  unfold event
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  next h' => rw [if_pos (h i j h')]
  next =>
    split
    · exact pair_nn v (P.pos _) (Q.pos _)
    · exact le_rfl

#print axioms group
#print axioms event_group
#print axioms event_mono

end MIPStar.Connes.Dinur.BridgeHybrid
