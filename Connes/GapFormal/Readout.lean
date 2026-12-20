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

/-- A fresh coordinate update leaves the tested label tuple unchanged (thm:rate). -/
lemma tag_update (T : Finset (Fin n)) (s : X → Y → A → C) {i} (hi : i ∉ T)
    (z : Sample n X Y) (x : X) (y : Y) : tag T s (update z i (x,y)) = tag T s z := by
  funext u j
  have hj : j.val ≠ i := fun h => hi (h ▸ j.property)
  simp only [tag, update_of_ne hj]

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

variable [Fintype K] [DecidableEq K] (T : Finset (Fin n))
  (s : Sample n X Y → (Fin n → A) → K) (t : Sample n X Y → (Fin n → B) → K)

/-- The mass in the entropy argument is precisely the probability of winning T (thm:rate). -/
lemma joint_survive (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) :
    ∑ k, joint G S.ψ (coarse (alice S) s k) (coarse (bob S) t k) = survive G S T := by
  unfold joint survive coarse
  rw [← expect_sum G (fun z k => pair S.ψ (group (alice S z).E (s z) k)
    (group (bob S z).E (t z) k))]
  simp only [group_match, h]
  rfl

/-- The rejected mass is the difference of the two nested success probabilities (thm:rate). -/
lemma miss_survive [DecidableEq A] [DecidableEq B]
    (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) (i : Fin n) :
    (∑ k, miss G S.ψ i (part (alice S) s k i) (part (bob S) t k i)) =
      survive G S T - survive G S (insert i T) := by
  unfold miss survive
  rw [← expect_sum G (fun z k => ∑ a, ∑ b, if G.V (z i).1 (z i).2 a b then 0 else
    pair S.ψ (part (alice S) s k i a z) (part (bob S) t k i b z)), ← expect_sub]
  apply congrArg (expect G)
  funext z
  unfold part
  rw [reject_group S.ψ _ _ _ _ (fun u : Fin n → A => u i) (fun v : Fin n → B => v i),
    ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [all_insert, h]
  by_cases hv : AllAt G T z u v <;> cases hg : G.V (z i).1 (z i).2 (u i) (v i) <;>
    simp [hv, alice, bob, QStrategy.corr, pair]

#print axioms joint_survive
#print axioms miss_survive
end MIPStar.GapFormal
