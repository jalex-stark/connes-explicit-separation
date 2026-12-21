import Connes.GapFormal.FactorsCost
import Connes.Dinur.BridgeJoin.Predicate

/-! Dinur/paper/power.tex, thm:rate. Repeated strategies and payoff regrouping. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1000000

/-- Notation for an ordinary QStrategy for Game.pow (thm:rate). -/
abbrev Play (n : ℕ) (X Y A B ι κ : Type) [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :=
  QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ι κ

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable {O P K : Type} [Fintype O] [Fintype P] [Fintype K] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

/-- Pair an answer table with a real payoff function (eq:inspect). -/
private def applyPay (k : A → B → ℝ) (f : A → B → ℝ) := ∑ a, ∑ b, k a b*f a b

omit [DecidableEq A] [DecidableEq B] in
/-- Interchange the payoff evaluation and a finite sum (eq:inspect). -/
private lemma through {D : Type} [Fintype D] (k : A → B → ℝ) (f : D → A → B → ℝ) :
    applyPay k (fun a b => ∑ d, f d a b) = ∑ d, applyPay k (f d) := by
  simp only [applyPay,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The payoff of an enabled point mass is its weight times the selected entry (eq:inspect). -/
private lemma atom (k : A → B → ℝ) (p : Prop) [Decidable p] (u : A) (v : B) (h : ℝ) :
    applyPay k (fun a b => if p ∧ u=a ∧ v=b then h else 0) = if p then k u v*h else 0 := by
  by_cases hp : p
  · simp [applyPay,hp,ite_and]
  · simp [applyPay,hp]

/-- Sum over a shared label to select exactly the pairs passing the comparison (eq:inspect). -/
theorem regroup (ψ : ι × κ → ℂ) (E : O → Op ι) (F : P → Op κ)
    (s : O → K) (t : P → K) (f : O → A) (g : P → B) (k : A → B → ℝ) :
    (∑ c, ∑ a, ∑ b, k a b * pair ψ
      (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
      (BridgeJoin.group F (fun v => (t v,g v)) (c,b))) =
    ∑ u, ∑ v, if s u = t v then k (f u) (g v)*pair ψ (E u) (F v) else 0 := by
  let r c a b := pair ψ (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
    (BridgeJoin.group F (fun v => (t v,g v)) (c,b))
  change (∑ c, applyPay k (r c)) = _
  rw [← through]
  simp only [r,BridgeJoin.group_answers,through,atom]


/-- Group the full outcome by its matched label and by the answer at the fresh coordinate
(thm:rate). -/
lemma reject_group (ψ : ι × κ → ℂ) (E : O → Op ι) (F : P → Op κ)
    (s : O → K) (t : P → K) (f : O → A) (g : P → B) (V : A → B → Bool) :
    (∑ k, ∑ a, ∑ b, if V a b then 0 else
      pair ψ (group E (fun u => (s u, f u)) (k,a))
        (group F (fun v => (t v, g v)) (k,b))) =
    ∑ u, ∑ v, if s u = t v then
      (if V (f u) (g v) then 0 else pair ψ (E u) (F v)) else 0 := by
  simpa only [ite_mul,zero_mul,one_mul] using
    regroup ψ E F s t f g (fun a b => if V a b then 0 else 1)

end MIPStar.GapFormal

/-! PRODUCT_CODE.md §2. A single joint finite strategy on the product alphabet. -/
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Fin n → Type}

section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder

section
set_option maxHeartbeats 1600000

/-- Both players can act on all their inputs at once (PRODUCT_CODE.md §2). -/
abbrev Play (X Y A B : Fin n → Type) (ι κ : Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] :=
  QStrategy (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) ι κ

variable {ι κ : Type}
/-- Acceptance of all coordinates in T (PRODUCT_CODE.md §2). -/
def AllAt (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) (z : Sample X Y)
    (u : ∀ i, A i) (v : ∀ i, B i) : Prop :=
  ∀ i ∈ T, (G i).V (z i).1 (z i).2 (u i) (v i) = true

/-- Passing an enlarged set means passing the added coordinate and the old set (PRODUCT_CODE.md
§2). -/
lemma all_insert (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) (z : Sample X Y)
    (u : ∀ i, A i) (v : ∀ i, B i) (i : Fin n) :
    AllAt G (insert i T) z u v ↔
      (G i).V (z i).1 (z i).2 (u i) (v i) = true ∧ AllAt G T z u v := by
  simp only [AllAt, Finset.forall_mem_insert]

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (S : Play X Y A B ι κ)

/-- Probability of the tested comparison event, before conditioning (PRODUCT_CODE.md §2). -/
def survive (T : Finset (Fin n)) : ℝ :=
  expect G fun z => ∑ u, ∑ v, if AllAt G T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

/-- Every strategy passes the empty set under the normalized law (PRODUCT_CODE.md §2). -/
theorem survive_empty (ht : ∀ i, (G i).total ≠ 0) : survive G S ∅ = 1 := by
  simp only [survive, AllAt, notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
    S.corr_isProb.sum_eq_one, expect_const G ht]

/-- Survival on the full set is the win probability of the product game (PRODUCT_CODE.md §2). -/
theorem survive_all : survive G S univ = (game G).winProb S.corr := by
  rw [survive, expect_split, Game.winProb]
  simp only [AllAt, Finset.mem_univ, forall_const, game, decide_eq_true_eq]

/-- Requiring more coordinates can only reduce the survival probability (PRODUCT_CODE.md §2). -/
theorem survive_mono : Antitone (survive G S) := by
  intro T U h
  apply expect_mono
  intro z
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  by_cases hu : AllAt G U z u v
  · have ht : AllAt G T z u v := fun j hj => hu j (h hj)
    rw [if_pos hu, if_pos ht]
  rw [if_neg hu]
  split
  · exact S.corr_isProb.nonneg _ _ _ _
  · exact le_rfl

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Comparison labels in their own alphabets. -/
section
set_option maxHeartbeats 1400000

variable {ι κ K : Type} {C : Fin n → Type}

/-- Tuple of comparison labels of the tested positions. -/
def tag (T : Finset (Fin n)) (s : ∀ i, X i → Y i → A i → C i) (z : Sample X Y) (u : ∀ i, A i) :
    ∀ i : ↥T, C i := fun i => s i (z i).1 (z i).2 (u i)

/-- Changing a question pair outside the tested set leaves its tag unchanged. -/
lemma tag_update (T : Finset (Fin n)) (s : ∀ i, X i → Y i → A i → C i) {i} (hi : i ∉ T)
    (z : Sample X Y) (x : X i) (y : Y i) : tag T s (update z i (x,y)) = tag T s z := by
  funext u j
  have hj : j.val ≠ i := fun h => hi (h ▸ j.property)
  simp only [tag, update_of_ne hj]

/-- Matching the two tags is equivalent to passing every tested coordinate. -/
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

/-- Effect of the summary of the actual answer string. -/
def coarse (k : K) (z : Sample X Y) := group (E z).E (s z) k

/-- Refine a summary by one local letter, retaining the original full-string POVM. -/
def part [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (a : A j) (z : Sample X Y) :=
  group (E z).E (fun u => (s z u, u j)) (k,a)

/-- Each measurement effect grouped by tag is positive. -/
lemma coarse_pos (k : K) (z : Sample X Y) : 0 ≤ coarse E s k z :=
  group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- The grouped measurement effects sum to the identity. -/
lemma coarse_total [Fintype K] (z : Sample X Y) : ∑ k, coarse E s k z = 1 :=
  (group_sum _ _).trans (E z).sum_eq_one

/-- Each refinement by an answer at one coordinate is positive. -/
lemma part_pos [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (a : A j) (z : Sample X Y) :
    0 ≤ part E s k j a z := group_pos (fun u => ((E z).posSemidef u).nonneg) _ _

/-- Summing the answer refinements recovers the tag effect. -/
lemma part_total [∀ i, DecidableEq (A i)] (k : K) (j : Fin n) (z : Sample X Y) :
    ∑ a, part E s k j a z = coarse E s k z :=
  group_refine _ _ (fun u : (∀ i, A i) => u j) _

end

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (G : ∀ i, Game (X i) (Y i) (A i)
  (B i)) (S : Play X Y A B ι κ)

/-- The full left measurement depends only on the string of left inputs. -/
def alice (z : Sample X Y) := S.alice (fun i => (z i).1)

/-- The full right measurement depends only on the string of right inputs. -/
def bob (z : Sample X Y) := S.bob (fun i => (z i).2)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Alice's measurement depends only on the left question in each pair. -/
lemma alice_at (i : Fin n) : LeftAt i (alice S) := by
  intro z x y y'
  apply congrArg S.alice
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Bob's measurement depends only on the right question in each pair. -/
lemma bob_at (i : Fin n) : RightAt i (bob S) := by
  intro z x x' y
  apply congrArg S.bob
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

variable [Fintype K] [DecidableEq K] (T : Finset (Fin n))
  (s : Sample X Y → (∀ i, A i) → K) (t : Sample X Y → (∀ i, B i) → K)

/-- The mass in the entropy argument is precisely the probability of winning T. -/
lemma joint_survive (h : ∀ z u v, s z u = t z v ↔ AllAt G T z u v) :
    ∑ k, joint G S.ψ (coarse (alice S) s k) (coarse (bob S) t k) = survive G S T := by
  unfold joint survive coarse
  rw [← expect_sum G (fun z k => pair S.ψ (group (alice S z).E (s z) k)
    (group (bob S z).E (t z) k))]
  simp only [group_match, h]
  rfl

/-- The rejected mass is the difference of the two nested success probabilities. -/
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

end

end

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Every tested subset of a single play. -/
section
open Connes.Dinur Connes.Dinur.Bridge Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1600000

variable {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (S : Play X Y A B ι κ)

/-- The probability of passing any fixed set of coordinates is nonnegative. -/
lemma survive_nn (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) : 0 ≤ survive G S T :=
  ((game G).winProb_nonneg S.corr_isProb).trans
    ((survive_all G S).symm.le.trans (survive_mono G S (subset_univ T)))

/-- A fixed set of comparisons, including the case of zero accepted mass. There are no
conditional assumptions on the repeated measurements or the answer distribution. -/
theorem tested [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] (cmp : ∀ i, Comparison (G i))
    (ht : ∀ i, (G i).total ≠ 0) (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : ∀ i, Correlation (G i) ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (T : Finset (Fin n)) :
    (1-ρ) * (a*(1-a)*δ * (Tᶜ.card:ℝ) * survive G S T -
      (1-a) * ∑ i ∈ Tᶜ, (survive G S T - survive G S (insert i T))) ≤
      a * (2 * survive G S T * (-Real.log (survive G S T))) := by
  classical
  haveI : ∀ i, Nonempty (X i) := by
    intro i
    by_contra! h
    exact ht i (by simp [Game.total])
  haveI : ∀ i, Nonempty (Y i) := by
    intro i
    by_contra! h
    exact ht i (by simp [Game.total])
  rcases (survive_nn S G T).eq_or_lt with hz | hp
  · have he (i : Fin n) : survive G S (insert i T) = 0 :=
      le_antisymm ((survive_mono G S (subset_insert _ _)).trans hz.ge) (survive_nn S G _)
    simp [he, ← hz]
  unfold Comparison at cmp
  choose C d s t hst using cmp
  let l := Tᶜ.toList
  have hi (i) (h : i ∈ l) : i ∉ T := by simpa [l] using h
  have hψ : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq, S.norm_ψ, Complex.one_re]
  have htag := tag_match G T s t hst
  have h := matching_exposure S.ψ (coarse (alice S) (tag T s)) (coarse (bob S) (tag T t))
    ht hq hd mc hr hu ha hb hψ l (nodup_toList _)
    (part (alice S) (tag T s)) (part (bob S) (tag T t))
    (by
      intro i h k z x y y'
      rw [coarse, coarse, alice_at S i z x y y', tag_update T s (hi i h), tag_update T s (hi i h)])
    (by
      intro i h k z x x' y
      rw [coarse, coarse, bob_at S i z x x' y, tag_update T t (hi i h), tag_update T t (hi i h)])
    (coarse_pos _ _) (coarse_pos _ _) (coarse_total _ _) (coarse_total _ _)
    (by
      intro i h k j a z x y y'
      simp only [part, alice_at S i z x y y', tag_update T s (hi i h)])
    (by
      intro i h k j b z x x' y
      simp only [part, bob_at S i z x x' y, tag_update T t (hi i h)])
    (part_pos _ _) (part_pos _ _) (part_total _ _) (part_total _ _)
    hp (joint_survive G S T _ _ htag)
  simpa only [l, length_toList, toList_toFinset, miss_survive G S T _ _ htag] using h

end

end MIPStar.GapFormal.Independent
