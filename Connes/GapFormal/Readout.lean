import Connes.GapFormal.Erase
import Connes.GapFormal.Play

/-! Dinur/paper/power.tex, thm:rate. The summary of a tested set is a tuple of
comparison labels. The fresh effects are coarse-grained from the same joint POVM. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1400000

variable {n : ℕ} {X Y A B ι κ K C : Type}

/-- Tuple of comparison labels of the tested positions (thm:rate). -/
def tag (T : Finset (Fin n)) (s : X → Y → A → C) (z : Sample n X Y) (u : Fin n → A) :
    ↥T → C := fun i => s (z i).1 (z i).2 (u i)

/-- The two label tuples agree exactly when all selected tests pass (thm:rate). -/
lemma tag_match (G : Game X Y A B) (T : Finset (Fin n)) (s : X → Y → A → C)
    (t : X → Y → B → C) (h : ∀ x y a b, G.V x y a b = true ↔ s x y a = t x y b)
    (z : Sample n X Y) (u : Fin n → A) (v : Fin n → B) :
    tag T s z u = tag T t z v ↔ AllAt G T z u v := by
  simp only [tag, funext_iff, AllAt, h, Subtype.forall]

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
variable [DecidableEq K] (E : Sample n X Y → POVM (Fin n → A) ι)
  (s : Sample n X Y → (Fin n → A) → K)

/-- Effect of the summary of the actual answer string (thm:rate). -/
def coarse (k : K) (z : Sample n X Y) := group (E z).E (s z) k

/-- Refine a summary by one local letter, retaining the original full-string POVM (thm:rate). -/
def part [DecidableEq A] (k : K) (j : Fin n) (a : A) (z : Sample n X Y) :=
  group (E z).E (fun u => (s z u, u j)) (k,a)

/-- Grouping answers by their tested labels preserves positivity (thm:rate). -/
lemma coarse_pos (k : K) (z : Sample n X Y) : 0 ≤ coarse E s k z :=
  group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- The label effects sum to the identity (thm:rate). -/
lemma coarse_total [Fintype K] (z : Sample n X Y) : ∑ k, coarse E s k z = 1 :=
  (group_sum _ _).trans (E z).sum_eq_one

/-- The refined effect at a label and fresh answer is positive (thm:rate). -/
lemma part_pos [DecidableEq A] (k : K) (j : Fin n) (a : A) (z : Sample n X Y) :
    0 ≤ part E s k j a z := group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- Summing over the fresh answer recovers its label effect (thm:rate). -/
lemma part_total [DecidableEq A] (k : K) (j : Fin n) (z : Sample n X Y) :
    ∑ a, part E s k j a z = coarse E s k z :=
  group_refine _ _ (fun u : Fin n → A => u j) _

end

variable [Fintype X] [Fintype Y] (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- The full left measurement depends only on the string of left inputs (thm:rate). -/
def alice (z : Sample n X Y) := S.alice (fun i => (z i).1)

/-- The full right measurement depends only on the string of right inputs (thm:rate). -/
def bob (z : Sample n X Y) := S.bob (fun i => (z i).2)

omit [Fintype X] [Fintype Y] in
/-- Alice's measurement depends only on her own question at each position (thm:rate). -/
lemma alice_at (i : Fin n) : LeftAt i (alice S) := by
  intro z x y y'
  apply congrArg S.alice
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

omit [Fintype X] [Fintype Y] in
/-- Bob's measurement depends only on his own question at each position (thm:rate). -/
lemma bob_at (i : Fin n) : RightAt i (bob S) := by
  intro z x x' y
  apply congrArg S.bob
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

end MIPStar.GapFormal
