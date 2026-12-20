import Connes.GapFormal.Play
import Connes.GapFormal.Subsets
import Connes.Dinur.TrialCost

/-! Dinur/paper/costproduct.tex, eq:countbound. Use one probability space for
the whole joint measurement. The random inspected subset is independent of it. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Connes.Dinur Connes.Dinur.CountLaw
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B ι κ : Type}

/-- Count the uniform subsets contained in the winning coordinates (eq:countbound). -/
private lemma count_sets (j : ℕ) (W : Finset (Fin n)) :
    layer j (fun T => if T ⊆ W then (1:ℝ) else 0) = avoid n j Wᶜ.card := by
  have he : {T ∈ sets n j | T ⊆ W} = powersetCard j W := by
    ext T
    simp only [mem_filter, mem_sets, mem_powersetCard, and_comm]
  have hc := W.card_le_univ
  rw [Fintype.card_fin] at hc
  rw [layer, ← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, sets, card_powersetCard,
    card_powersetCard, card_univ, Fintype.card_fin, avoid, card_compl, Fintype.card_fin,
    Nat.sub_sub_self hc]

/-- The passing coordinates in one actual pair of answers (eq:countbound). -/
def wins (G : Game X Y A B) (z : Sample n X Y) (u : Fin n → A) (v : Fin n → B) : Finset (Fin n) :=
  {i | G.V (z i).1 (z i).2 (u i) (v i) = true}

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Integrate a function of the complete outcome, before sampling test positions (eq:countbound). -/
def playMean (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) : ℝ :=
  expect G fun z => ∑ u, ∑ v, S.corr (fun i => (z i).1) (fun i => (z i).2) u v * f z u v

/-- A nonnegative observable has nonnegative average over the full play (eq:countbound). -/
lemma playMean_nonneg {f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ}
    (h : ∀ z u v, 0 ≤ f z u v) : 0 ≤ playMean G S f :=
  sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => G.μ_nonneg _ _)
    (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (S.corr_isProb.nonneg _ _ _ _) (h z u v))

/-- The joint play has unit mass on a normalized game (eq:countbound). -/
lemma playMean_one (ht : G.total ≠ 0) : playMean G S (fun _ _ _ => 1) = 1 := by
  simp only [playMean, mul_one, S.corr_isProb.sum_eq_one, expect_const G ht]

/-- Move a fixed scalar inside the full play average (eq:countbound). -/
lemma playMean_scale (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) (a : ℝ) :
    playMean G S f * a = playMean G S (fun z u v => f z u v * a) := by
  simp only [playMean, expect, Finset.sum_mul, mul_assoc]

/-- Sum observables before or after averaging the play (eq:countbound). -/
lemma playMean_sum {I : Type} (s : Finset I)
    (f : I → Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    (∑ i ∈ s, playMean G S (f i)) = playMean G S (fun z u v => ∑ i ∈ s, f i z u v) := by
  unfold playMean expect
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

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

/-- Express survival as the expectation of an indicator on a full play (eq:countbound). -/
private lemma play_survive (T : Finset (Fin n)) :
    survive G S T = playMean G S (fun z u v => if T ⊆ wins G z u v then 1 else 0) := by
  unfold survive playMean
  congr 1
  funext z
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have he : T ⊆ wins G z u v ↔ AllAt G T z u v := by
    simp only [Finset.subset_iff, wins, mem_filter, mem_univ, true_and, AllAt]
  simp only [he, mul_ite, mul_one, mul_zero]

/-- The *same* law gives all survival probabilities for uniformly inspected sets, even when the
joint answer distribution has no permutation symmetry (eq:countbound). -/
theorem pass_eq (j : ℕ) :
    CountLaw.pass n (failure G S) j = layer j (survive G S) := by
  unfold CountLaw.pass
  rw [group_failure G S (avoid n j)]
  simp_rw [← count_sets]
  unfold layer
  simp_rw [play_survive]
  rw [playMean_sum, div_eq_mul_inv, playMean_scale]
  simp only [div_eq_mul_inv]

/-- The atom at zero equals the uncapped score for this very play (eq:countbound). -/
theorem zero_eq : failure G S 0 = (G.pow n).winProb S.corr := by
  rw [← all_tests n (failure G S), pass_eq, layer_all, survive_all]

#print axioms counts
#print axioms pass_eq
#print axioms zero_eq
end MIPStar.GapFormal.Signal
