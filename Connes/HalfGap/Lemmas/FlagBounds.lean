import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.Samples
import Mathlib.Tactic.FinCases

/-! Dinur/paper/power.tex lem:expose. Matched outcomes contribute their
actual probability at both ends of the mixed exposure. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1200000
variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B}
  (ψ : ι × κ → ℂ) (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- The two endpoint entropy contributions share the same match probability (lem:expose). -/
theorem flag_budget (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n))
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, (potential G ψ (M k) (lastFlag G l (N k)) -
      potential G ψ (firstFlag G l (M k)) (N k))) ≤ 2 * p * (-Real.log p) := by
  have hl := potential_bounds G ψ (fun k => firstFlag G l (M k)) N ht hψ
    (fun k => first_pos G l (mp k)) np
    (fun z => (first_sum G l M hM z).trans (congrFun (first_one G l) z)) hN hp
    ((sum_congr rfl fun k _ => joint_first G ψ ht l (M k) (fun i hi => hR i hi k)).trans hmass)
  have hr := potential_bounds G ψ M (fun k => lastFlag G l (N k)) ht hψ
    mp (fun k => last_pos G l (np k)) hM
    (fun z => (last_sum G l N hN z).trans (congrFun (last_one G l) z)) hp
    ((sum_congr rfl fun k _ => joint_last G ψ ht l (fun i hi => hL i hi k) (N k)).trans hmass)
  rw [sum_sub_distrib]
  linarith only [hl.1,hr.2]
variable [Nonempty A] [Nonempty B] {ρ δ a : ℝ}

/-- Sum the one-label telescope and use the matched entropy budget (lem:expose). -/
theorem matching_exposure (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → Fin n → A → Sample n X Y → Op ι) (f : K → Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    (he : ∀ i ∈ l, ∀ k j u, LeftAt i (e k j u)) (hf : ∀ i ∈ l, ∀ k j v, RightAt i (f k j v))
    (ep : ∀ k j u z, 0 ≤ e k j u z) (fp : ∀ k j v z, 0 ≤ f k j v z)
    (et : ∀ k j z, ∑ u, e k j u z = M k z) (ft : ∀ k j z, ∑ v, f k j v z = N k z)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (1-ρ) * (a*(1-a)*δ*l.length*p -
      (1-a) * ∑ i ∈ l.toFinset, ∑ k, miss G ψ i (e k i) (f k i)) ≤
    a * (2*p*(-Real.log p)) := by
  have h := sum_le_sum (s := univ) fun k _ =>
    telescope ht hq hd mc hr hu ha hb ψ l hl (M k) (N k) (e k) (f k)
      (fun i hi => hL i hi k) (fun i hi => hR i hi k)
      (fun i hi => he i hi k) (fun i hi => hf i hi k) (ep k) (fp k) (et k) (ft k)
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,hmass,
    ← Finset.mul_sum,sum_comm (s := univ) (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (flag_budget ψ M N ht hψ l hL hR mp np hM hN hp hmass) ha.le)

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, thm:rate. A repeated strategy has a joint answer on the
whole string. The event at a set of coordinates is defined on this very same play. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped Classical MatrixOrder
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B ι κ : Type}

/-- Acceptance of all coordinates in T (thm:rate). -/
def AllAt (G : Game X Y A B) (T : Finset (Fin n)) (z : Sample n X Y)
    (u : Fin n → A) (v : Fin n → B) : Prop :=
  ∀ i ∈ T, G.V (z i).1 (z i).2 (u i) (v i) = true

/-- Inserting one test requires both its acceptance and survival on the old set (thm:rate). -/
lemma all_insert (G : Game X Y A B) (T : Finset (Fin n)) (z : Sample n X Y)
    (u : Fin n → A) (v : Fin n → B) (i : Fin n) :
    AllAt G (insert i T) z u v ↔
      G.V (z i).1 (z i).2 (u i) (v i) = true ∧ AllAt G T z u v := by
  simp only [AllAt, Finset.forall_mem_insert]
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Probability of the tested comparison event, before conditioning (thm:rate). -/
def survive (T : Finset (Fin n)) : ℝ :=
  expect G fun z => ∑ u, ∑ v, if AllAt G T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

/-- The empty family of tests accepts with probability one (thm:rate). -/
theorem survive_empty (ht : G.total ≠ 0) : survive G S ∅ = 1 := by
  simp only [survive, AllAt, notMem_empty, IsEmpty.forall_iff, implies_true, if_true,
    S.corr_isProb.sum_eq_one, expect_const G ht]

/-- Survival on all positions is the actual repeated-game score (thm:rate). -/
theorem survive_all : survive G S univ = (G.pow n).winProb S.corr := by
  rw [survive, expect_split, Game.winProb]
  simp only [AllAt, Finset.mem_univ, forall_const, Game.pow, decide_eq_true_eq]

/-- Adding tests can only reduce survival (thm:rate). -/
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

end MIPStar.GapFormal
end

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

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, thm:rate. Apply the matching exposure theorem to an
arbitrary strategy for the power and an arbitrary fixed set of tested coordinates. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1600000
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {ρ δ a : ℝ} (S : Play n X Y A B ι κ)

/-- Survival on any set is a nonnegative sum of outcome probabilities (thm:rate). -/
lemma survive_nn (G : Game X Y A B) (T : Finset (Fin n)) : 0 ≤ survive G S T :=
  ((G.pow n).winProb_nonneg S.corr_isProb).trans
    ((survive_all G S).symm.le.trans (survive_mono G S (subset_univ T)))

/-- A fixed set of comparisons, including the case of zero accepted mass. There are no
conditional assumptions on the repeated measurements or the answer distribution (thm:rate). -/
theorem tested [Nonempty A] [Nonempty B] (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (T : Finset (Fin n)) :
    (1-ρ) * (a*(1-a)*δ * (Tᶜ.card:ℝ) * survive G S T -
      (1-a) * ∑ i ∈ Tᶜ, (survive G S T - survive G S (insert i T))) ≤
      a * (2 * survive G S T * (-Real.log (survive G S T))) := by
  classical
  haveI : Nonempty X := by
    by_contra! h
    exact ht (by simp [Game.total])
  haveI : Nonempty Y := by
    by_contra! h
    exact ht (by simp [Game.total])
  rcases (survive_nn S G T).eq_or_lt with hz | hp
  · have he (i : Fin n) : survive G S (insert i T) = 0 :=
      le_antisymm ((survive_mono G S (subset_insert _ _)).trans hz.ge) (survive_nn S G _)
    simp [he, ← hz]
  obtain ⟨C, _, s, t, hst⟩ := cmp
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

end MIPStar.GapFormal
end

/-! Dinur/paper/correl.tex, eq:correl. Uniform j-subset probabilities are defined on
the original strategy. Uniformization uses one global entropy tangent. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset
set_option maxHeartbeats 1200000
variable {n j : ℕ}
variable {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {ρ δ a : ℝ} (S : Play n X Y A B ι κ)

/-- p_j in paper/power.tex. No postselection has been performed (eq:correl). -/
def chances (G : Game X Y A B) (S : Play n X Y A B ι κ) (j : ℕ) : ℝ := layer j (survive G S)

/-- The initial layer has unit success probability (eq:correl). -/
lemma chances_zero (ht : G.total ≠ 0) : chances G S 0 = 1 :=
  (layer_zero _).trans (survive_empty G S ht)

/-- The last layer gives the joint strategy's score (eq:correl). -/
lemma chances_all (G : Game X Y A B) : chances G S n = (G.pow n).winProb S.corr :=
  (layer_all _).trans (survive_all G S)

/-- Average survival decreases as the number of tested positions grows (eq:correl). -/
lemma chances_mono (G : Game X Y A B) : Antitone (chances G S) :=
  layer_antitone (survive_mono G S) (survive_nn S G)
variable [Nonempty A] [Nonempty B]

end MIPStar.GapFormal
end

/-! Dinur/paper/costproduct.tex, eq:countbound. Use one probability space for
the whole joint measurement. The random inspected subset is independent of it. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.CountLaw
open scoped Classical
set_option maxHeartbeats 800000
variable {n : ℕ} {X Y A B ι κ : Type}

/-- The passing coordinates in one actual pair of answers (eq:countbound). -/
def wins (G : Game X Y A B) (z : Sample n X Y) (u : Fin n → A) (v : Fin n → B) : Finset (Fin n) :=
  {i | G.V (z i).1 (z i).2 (u i) (v i) = true}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- The failure count of costproduct.tex for the given finite strategy (eq:countbound). -/
def failure (f : ℕ) : ℝ :=
  playMean G S fun z u v => if (wins G z u v)ᶜ.card = f then 1 else 0

/-- Grouping by failure count for any real test on that count (eq:countbound). -/
theorem group_failure (a : ℕ → ℝ) :
    (∑ f ∈ range (n+1), failure G S f * a f) =
      playMean G S (fun z u v => a (wins G z u v)ᶜ.card) := by
  simp only [failure, playMean_scale]
  rw [playMean_sum]
  congr 1
  funext z u v
  have h : (wins G z u v)ᶜ.card ∈ range (n+1) := by
    rw [mem_range, Nat.lt_succ_iff]
    simpa only [Fintype.card_fin] using (wins G z u v)ᶜ.card_le_univ
  rw [sum_eq_single_of_mem _ h, if_pos rfl, one_mul]
  intro f _ hf
  rw [if_neg (Ne.symm hf), zero_mul]

/-- The common distribution in eq:countbound has total mass one. -/
theorem counts (ht : G.total ≠ 0) : Transfer.Counts n (failure G S) := by
  refine ⟨fun _ _ => playMean_nonneg G S (by intros; split <;> norm_num), ?_⟩
  simpa only [mul_one] using
    (group_failure G S (fun _ => 1)).trans (playMean_one G S ht)

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costproduct.tex, eq:support and eq:countbound. The input here
is a surviving-trial estimate for joint strategies. No count, tail or pointwise
versus supremum assumptions are made. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Real Connes.Dinur Connes.Dinur.CountLaw Connes.Dinur.Transfer
set_option maxHeartbeats 1500000
variable {X Y A B I : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (G : Game X Y A B) {n : ℕ}

/-- Uniform strict margins for the two published targets (eq:support). -/
theorem cutoff :
    500022277/1001459503 + 4*exp (-(87/10)) < 499961/1000000 ∧
    499302385/1000055333 + 4*exp (-(87/10)) < 499942/1000000 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : 2.38691 ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.38691) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/2.38691^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  constructor <;> linarith only [tail]

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costexpose.tex, eq:nu. Change the one-coordinate law on
the actual joint play. The fresh position is uniform outside the exposed set. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n j : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Conditional survival given a question string lies in the unit interval (eq:nu). -/
lemma given_interval (T : Finset (Fin n)) (z : Sample n X Y) :
    given G S T z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ => by
      split <;> [exact S.corr_isProb.nonneg ..; exact le_rfl]
  · rw [← S.corr_isProb.sum_eq_one (fun i => (z i).1) (fun i => (z i).2)]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => by
      split <;> [exact le_rfl; exact S.corr_isProb.nonneg ..]

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costproduct.tex, maximum lengths. Encoding a local question
is a deterministic map. Sum the original weights on its fibers, including all
overflows in the question flag. No independence between the two players. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 800000
variable {X Y U V A B C D : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
variable (G : Game X Y A B) (x : X → U) (y : Y → V) (test : U → V → C → D → Bool)

/-- Use the project's table format with unchanged finite and commuting values (sec:product). -/
theorem Discrete.table [Fintype A] [Fintype B] (h : Discrete G) :
    ∃ C : CGame, C.nX = Fintype.card X ∧ C.nY = Fintype.card Y ∧
      C.nA = Fintype.card A ∧ C.nB = Fintype.card B ∧
      C.coValue = G.coValue ∧ C.qValue = G.qValue := by
  obtain ⟨c,w,hc,hw⟩ := h
  let e := describe_labels G w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B) hc hw
  exact ⟨describe G w (Fintype.equivFin X) (Fintype.equivFin Y)
    (Fintype.equivFin A) (Fintype.equivFin B),rfl,rfl,rfl,rfl,e.co_eq.symm,e.q_eq.symm⟩

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costterminal.tex. Keep the two types
separate even where the widths coincide. False denotes type X and true type Y. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.Packing
set_option maxHeartbeats 1500000

/-- Line, batch, full, or a prefix with zero-based stage index (sec:terminal). -/
abbrev Role := Fin 3 ⊕ Fin 19

/-- Pair the endpoint type with its prompt role (sec:terminal). -/
abbrev Kind := Bool × Role

/-- The five measured weights for an endpoint (sec:terminal). -/
structure Measured where
  P : ℕ
  J : ℕ
  I : ℕ
  A : ℕ
  C : ℕ

/-- Total measured weight at one endpoint (sec:terminal). -/
def Measured.total (v : Measured) := v.P + v.J + v.I + v.A + v.C

/-- All integer sampling parameters and widths needed at the two endpoints. The common scale for
the measured and variation coefficients is 10^8. The mixing coefficient is expressed in
thousandths (sec:terminal). -/
structure Tariff where
  measured : Bool → Measured
  cross : ℕ
  mix : ℕ
  line : ℕ
  batch : ℕ
  full : ℕ
  addr : Bool → ℕ
  slots : ℕ

namespace Tariff
variable (t : Tariff)

/-- Total weight of the two measured endpoints and the cross test (sec:terminal). -/
def total := (t.measured false).total + (t.measured true).total + t.cross

/-- Normalization for independent prompts over both endpoints (sec:terminal). -/
def variation := 2 * (t.line + t.batch + t.full)

/-- Convert the mixing weight from thousandths to a probability (sec:terminal). -/
def rho : ℝ := t.mix / 1000

/-- Each symmetric test contributes both endpoints. The other tests use fair orientation and the
prefix stages are uniform (sec:terminal). -/
def mu (i : Kind) : ℝ :=
  let v := t.measured i.1
  (match i.2 with
    | .inl k => ![2*(v.P:ℝ) + v.J + v.A, 2*(v.I:ℝ) + v.J, (v.A:ℝ) + v.C + t.cross] k
    | .inr _ => (v.C:ℝ) / 19) / (2*t.total)

/-- Independent prompt law supported on line, batch and full prompts (sec:terminal). -/
def nu (i : Kind) : ℝ :=
  (match i.2 with
    | .inl k => ![(t.line:ℝ), t.batch, t.full] k
    | .inr _ => 0) / t.variation

/-- Physical format law after mixing measured and independent draws (sec:terminal). -/
def marginal (i : Kind) := t.rho * t.mu i + (1-t.rho) * t.nu i

/-- Three flags, the address fields, and the visible random data. Prefix flags include the
five-bit stage (sec:terminal). -/
def questions (i : Kind) : ℕ :=
  let both := 3 + t.addr false + t.addr true + 180
  match i.2 with
  | .inl k => ![3+t.addr i.1+18*19,3+t.addr i.1+18*(2*19+3),both+18*(19+66)] k
  | .inr j => both + 5 + 18*j.val

/-- Reply length for each endpoint and role (sec:terminal). -/
def answers (i : Kind) : ℕ :=
  match i.2 with
  | .inl k => ![14*18,t.slots*8,20*18+19*16] k
  | .inr _ => 66*18

/-- Collect the format law and both length functions (sec:terminal). -/
def widths : WidthLaw Kind := ⟨t.marginal,t.questions,t.answers⟩

end Tariff
end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costproduct.tex, eq:support. The likelihood ratio of an
independent prompt depends only on the format, type and prefix stage. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.Transfer
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace Tariff
variable (t : Tariff)
variable {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- A single common format law for either player (eq:support). -/
def HasLaw (f : X × Y → Kind) :=
  push (fun z : X × Y => G.μ z.1 z.2) f = t.marginal
variable [Fintype A] [Fintype B]

end Tariff
end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costproduct.tex, maximum lengths. Simulate the player's
packed strategy by local coarse graining of its ordinary finite POVM. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur.BridgeJoin
open scoped Classical MatrixOrder
set_option maxHeartbeats 800000
variable {X Y U V A B C D ι κ : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The mass of a single atom restricted by a test (sec:product). -/
private lemma atom [DecidableEq A] [DecidableEq B] (u : A) (v : B) (p : ℝ)
    (t : A → B → Bool) :
    mass (fun a b => if u = a ∧ v = b then p else 0) t = if t u v then p else 0 := by
  simpa only [true_and, if_true, mul_ite, mul_one, mul_zero] using mass_atom True u v p t
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costproduct.tex and costterminal.tex. Two questions and two
answers in total. On either overflow the verifier uses equal constant summaries. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n q a : ℕ} {X Y A B I : Type} [Fintype X] [Fintype Y]
  {d : WidthLaw I} (G : Game X Y A B) (c : Codec d X A) (e : Codec d Y B)

/-- The packet test agrees with the power on questions and answers within the caps (sec:product). -/
private lemma good (x : Fin n → X) (y : Fin n → Y)
    (h : ¬(d.excess q a (fun i => c.kind (x i)) ∨ d.excess q a (fun i => e.kind (y i))))
    (u v : Fin (2^a)) :
    packetTest G c e (c.send q x) (e.send q y) u v = (G.pow n).V x y (c.read x u) (e.read y v) := by
  simp only [WidthLaw.excess, not_or, not_lt] at h
  rw [Codec.send, Codec.send, dif_pos h.1.1, dif_pos h.2.1, packetTest]
  exact if_pos ⟨h.1.2,h.2.2⟩
variable [Fintype A] [Fintype B] [Fintype I]

end MIPStar.GapFormal.Signal
end

/-! Dinur/paper/costterminal.tex. Specify the final verifier by an actual
finite description, using one common scaling of the integer weights.
Every conclusion refers to this particular table. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.Transfer
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {X Y A B : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {t : Tariff}

/-- Structural properties of a terminal slot, separate from the operator bound (sec:terminal). -/
structure Rules (t : Tariff) (G : Game X Y A B)
    (c : Codec t.widths X A) (e : Codec t.widths Y B) : Prop where
  nz : G.total ≠ 0
  discrete : Discrete G
  comparison : Comparison G
  mirrors : Mirrors G.V
  visible : Visible G c e
  left : t.HasLaw G (fun z => c.kind z.1)
  right : t.HasLaw G (fun z => e.kind z.2)

end MIPStar.GapFormal.Signal
end
