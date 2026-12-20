import Connes.GapFormal.FactorsSurvive

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Comparison labels in their own alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1400000

variable {ι κ K : Type} {C : Fin n → Type}

/-- Tuple of comparison labels of the tested positions (lem:expose). -/
def tag (T : Finset (Fin n)) (s : ∀ i, X i → Y i → A i → C i) (z : Sample X Y) (u : ∀ i, A i) :
    ∀ i : ↥T, C i := fun i => s i (z i).1 (z i).2 (u i)

/-- Changing a question pair outside the tested set leaves its tag unchanged (lem:expose). -/
lemma tag_update (T : Finset (Fin n)) (s : ∀ i, X i → Y i → A i → C i) {i} (hi : i ∉ T)
    (z : Sample X Y) (x : X i) (y : Y i) : tag T s (update z i (x,y)) = tag T s z := by
  funext u j
  have hj : j.val ≠ i := fun h => hi (h ▸ j.property)
  simp only [tag, update_of_ne hj]

/-- Matching the two tags is equivalent to passing every tested coordinate (lem:expose). -/
lemma tag_match (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n))
    (s : ∀ i, X i → Y i → A i → C i)
    (t : ∀ i, X i → Y i → B i → C i)
      (h : ∀ i x y a b, (G i).V x y a b = true ↔ s i x y a = t i x y b)
    (z : Sample X Y) (u : ∀ i, A i) (v : ∀ i, B i) :
    tag T s z u = tag T t z v ↔ AllAt G T z u v := by
  simp only [tag, funext_iff, AllAt, h, Subtype.forall]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable [DecidableEq K] (E : Sample X Y → POVM (∀ i, A i) ι)
  (s : Sample X Y → (∀ i, A i) → K)

/-- Effect of the summary of the actual answer string (lem:expose). -/
def coarse (k : K) (z : Sample X Y) := group (E z).E (s z) k

/-- Refine a summary by one local letter, retaining the original full-string POVM (lem:expose). -/
def part [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (a : A j) (z : Sample X Y) :=
  group (E z).E (fun u => (s z u, u j)) (k,a)

/-- Each measurement effect grouped by tag is positive (lem:expose). -/
lemma coarse_pos (k : K) (z : Sample X Y) : 0 ≤ coarse E s k z :=
  group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- The grouped measurement effects sum to the identity (lem:expose). -/
lemma coarse_total [Fintype K] (z : Sample X Y) : ∑ k, coarse E s k z = 1 :=
  (group_sum _ _).trans (E z).sum_eq_one

/-- Each refinement by an answer at one coordinate is positive (lem:expose). -/
lemma part_pos [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (a : A j) (z : Sample X Y) :
    0 ≤ part E s k j a z := group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- Summing the answer refinements recovers the tag effect (lem:expose). -/
lemma part_total [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (z : Sample X Y) :
    ∑ a, part E s k j a z = coarse E s k z :=
  group_refine _ _ (fun u : (∀ i, A i) => u j) _

end

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (G : ∀ i, Game (X i) (Y i) (A i)
  (B i)) (S : Play X Y A B ι κ)

/-- The full left measurement depends only on the string of left inputs (lem:expose). -/
def alice (z : Sample X Y) := S.alice (fun i => (z i).1)

/-- The full right measurement depends only on the string of right inputs (lem:expose). -/
def bob (z : Sample X Y) := S.bob (fun i => (z i).2)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Alice's measurement depends only on the left question in each pair (lem:expose). -/
lemma alice_at (i : Fin n) : LeftAt i (alice S) := by
  intro z x y y'
  apply congrArg S.alice
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Bob's measurement depends only on the right question in each pair (lem:expose). -/
lemma bob_at (i : Fin n) : RightAt i (bob S) := by
  intro z x x' y
  apply congrArg S.bob
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

variable [Fintype K] [DecidableEq K] (T : Finset (Fin n))
  (s : Sample X Y → (∀ i, A i) → K) (t : Sample X Y → (∀ i, B i) → K)

/-- The mass in the entropy argument is precisely the probability of winning T (lem:expose). -/
lemma joint_survive (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) :
    ∑ k, joint G S.ψ (coarse (alice S) s k) (coarse (bob S) t k) = survive G S T := by
  unfold joint survive coarse
  rw [← expect_sum G (fun z k => pair S.ψ (group (alice S z).E (s z) k)
    (group (bob S z).E (t z) k))]
  simp only [group_match, h]
  rfl

/-- The rejected mass is the difference of the two nested success probabilities (lem:expose). -/
lemma miss_survive [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) (i : Fin n) :
    (∑ k, miss G S.ψ i (part (alice S) s k i) (part (bob S) t k i)) =
      survive G S T - survive G S (insert i T) := by
  unfold miss survive
  rw [← expect_sum G (fun z k => ∑ a, ∑ b, if (G i).V (z i).1 (z i).2 a b then 0 else
    pair S.ψ (part (alice S) s k i a z) (part (bob S) t k i b z)), ← expect_sub]
  apply congrArg (expect G)
  funext z
  unfold part
  rw [reject_group S.ψ _ _ _ _ (fun u : (∀ i, A i) => u i) (fun v : (∀ i, B i) => v i),
    ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [all_insert, h]
  by_cases hv : AllAt G T z u v <;> cases hg : (G i).V (z i).1 (z i).2 (u i) (v i) <;>
    simp [hv, alice, bob, QStrategy.corr, pair]

#print axioms joint_survive
#print axioms miss_survive

end MIPStar.GapFormal.Independent
