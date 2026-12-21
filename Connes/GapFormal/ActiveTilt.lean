import Connes.GapFormal.FactorsTests
import Connes.GapFormal.Coins
import Connes.Dinur.InspectLaw
import Connes.GapFormal.Covariance

/-! Averages over a full play, before inspecting any of its positions (eq:countbound). -/
noncomputable section

namespace MIPStar.GapFormal.Signal
open Independent hiding Sample Play
open Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B ι κ : Type}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Integrate a function of the complete outcome, before sampling test positions. -/
def playMean (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) : ℝ :=
  expect (copies n G) fun z => ∑ u, ∑ v, S.corr (fun i => (z i).1) (fun i => (z i).2) u v * f z u v

/-- A nonnegative observable has nonnegative average over the full play. -/
lemma playMean_nonneg {f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ}
    (h : ∀ z u v, 0 ≤ f z u v) : 0 ≤ playMean G S f :=
  sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => G.μ_nonneg _ _)
    (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (S.corr_isProb.nonneg _ _ _ _) (h z u v))

/-- The joint play has unit mass on a normalized game. -/
lemma playMean_one (ht : G.total ≠ 0) : playMean G S (fun _ _ _ => 1) = 1 := by
  simp only [playMean, mul_one, S.corr_isProb.sum_eq_one, expect_const (copies n G) (fun _ => ht)]

/-- Move a fixed scalar inside the full play average. -/
lemma playMean_scale (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) (a : ℝ) :
    playMean G S f * a = playMean G S (fun z u v => f z u v * a) := by
  simp only [playMean, Independent.expect, Finset.sum_mul, mul_assoc]

/-- Sum observables before or after averaging the play. -/
lemma playMean_sum {I : Type} (s : Finset I)
    (f : I → Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    (∑ i ∈ s, playMean G S (f i)) = playMean G S (fun z u v => ∑ i ∈ s, f i z u v) := by
  unfold playMean Independent.expect
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp only [mul_sum]

/-- Pass probability on the chosen subset, conditional on both whole words (eq:nu). -/
def given (T : Finset (Fin n)) (z : Sample n X Y) : ℝ :=
  ∑ u, ∑ v, if AllAt (copies n G) T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

end MIPStar.GapFormal.Signal

/-! Dinur/paper/costrest.tex eq:inspect. The coin is active with the
posterior probability of the active roles given the visible pair. When it
is active count the failure of the complete comparison at that pair.
Passing all real comparisons implies zero such failures. -/
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Finset

section
open scoped Classical
set_option maxHeartbeats 1000000

/-- The conditional chance of the five active roles. -/
structure Active (X Y : Type) where
  prob : X → Y → ℝ
  bounds : ∀ x y, prob x y ∈ Set.Icc (0:ℝ) 1

variable {n : ℕ} {X Y A B ι κ : Type} (G : Game X Y A B) (a : Active X Y)

/-- Vector of active probabilities conditioned on the visible questions. -/
def Active.word (a : Active X Y) (z : Sample n X Y) : Fin n → ℝ :=
  fun i => a.prob (z i).1 (z i).2

/-- Each visible active probability is in the unit interval. -/
lemma Active.word_bounds (z : Sample n X Y) (i : Fin n) :
    a.word z i ∈ Set.Icc (0:ℝ) 1 := a.bounds _ _

/-- Per-position predicate on the actual answer strings. -/
def checks (z : Sample n X Y) (u : Fin n → A) (v : Fin n → B) : Fin n → Bool :=
  fun i => G.V (z i).1 (z i).2 (u i) (v i)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (S : Play n X Y A B ι κ)

/-- The joint play average respects pointwise order. -/
lemma mean_mono {f g : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ}
    (h : ∀ z u v, f z u v ≤ g z u v) : playMean G S f ≤ playMean G S g :=
  expect_mono _ fun z => sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h z u v) (S.corr_isProb.nonneg _ _ _ _)

/-- Move a left scalar outside the joint play average. -/
lemma mean_scale (c : ℝ) (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    playMean G S (fun z u v => c*f z u v) = c*playMean G S f := by
  simp only [playMean,Finset.mul_sum,mul_left_comm c,Independent.expect]

/-- Subtract observables before or after averaging. -/
lemma mean_sub (f g : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    playMean G S (fun z u v => f z u v - g z u v) =
      playMean G S f - playMean G S g := by
  simp only [playMean,mul_sub,sum_sub_distrib,expect_sub]

/-- Failure count law shared by every inspection probability q. -/
def law (j : ℕ) := playMean G S fun z u v =>
  ∑ b : Mask n, if Coin.count b = j then Coin.mass (Coin.failure (a.word z) (checks G z u v)) b
    else 0

/-- Group all active-failure masks by their failure counts. -/
theorem group_law (f : ℕ → ℝ) :
    (∑ j ∈ range (n+1), law G a S j * f j) =
    playMean G S (fun z u v => ∑ b : Mask n,
      Coin.mass (Coin.failure (a.word z) (checks G z u v)) b * f (Coin.count b)) := by
  simp only [law,playMean_scale]
  rw [playMean_sum]
  congr 1
  funext z u v
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by
    simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff,Coin.count_le,if_true]

/-- The actual joint play gives a normalized count law supported through n. -/
theorem law_counts (ht : G.total ≠ 0) : Transfer.Counts n (law G a S) := by
  refine ⟨fun _ _ => playMean_nonneg _ _ fun z u v => sum_nonneg fun b _ => ?_,?_⟩
  · split
    · exact Coin.nonnegative _ _ (a.word_bounds z) b
    · exact le_rfl
  · simpa only [mul_one,Coin.normalize,playMean_one G S ht] using group_law G a S (fun _ => 1)

/-- Winning every comparison implies zero active failures. -/
theorem win_le : (G.pow n).winProb S.corr ≤ law G a S 0 := by
  refine (survive_all (copies n G) S).symm.le.trans ?_
  refine expect_mono (copies n G) fun z => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have hn := S.corr_isProb.nonneg (fun i => (z i).1) (fun i => (z i).2) u v
  have h (b : Mask n) := Coin.nonnegative _ (checks G z u v) (a.word_bounds z) b
  split
  · rename_i hV
    have he : Coin.mass (Coin.failure (a.word z) (checks G z u v)) (fun _ => false) = 1 := by
      simp [Coin.mass,Coin.failure,Coin.bad,checks,fun i => hV i (mem_univ i)]
    apply le_mul_of_one_le_right hn
    apply le_trans _ (single_le_sum _ (mem_univ (fun _ : Fin n => false)))
    · simp [he,Coin.count]
    · intro b _
      split
      · exact h b
      · exact le_rfl
  · exact mul_nonneg hn (sum_nonneg fun b _ => by split; exact h b; exact le_rfl)

/-- Averaged survival with Bernoulli inspections of the active trials only. -/
def passed (q : ℝ) := playMean G S fun z u v =>
  Coin.pass (a.word z) (checks G z u v) q

/-- Average the conditional count-weighted survival mass over the full play. -/
def rejected (q : ℝ) := playMean G S fun z u v =>
  Coin.loss (a.word z) (checks G z u v) q

/-- The pass statistic of the count law is the observed survival mass. -/
theorem law_pass (c : Inspect.Row) : c.pass n (law G a S) = passed G a S c.q := by
  rw [Inspect.Row.pass,group_law G a S (fun j => c.q^j)]
  simp only [passed,Coin.pass_failure]

/-- The loss statistic of the count law is the observed weighted failure mass. -/
theorem law_loss (c : Inspect.Row) : c.loss n (law G a S) = rejected G a S c.q := by
  simp only [Inspect.Row.loss,mul_assoc]
  rw [group_law G a S (fun j => c.q^j * j)]
  simp only [rejected,← mul_assoc,Coin.loss_failure]

end

/-! Use the actual survival conditional
on the visible draw to take the covariance. Integrating out any remaining
role randomness can only lower the variance of the tilt. -/
set_option maxHeartbeats 900000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (w : X → Y → ℝ) {q : ℝ}

/-- The probability of passing the inspections given both question words. -/
def conditional (q : ℝ) (z : Sample n X Y) :=
  ∑ u, ∑ v, S.corr (fun i => (z i).1) (fun i => (z i).2) u v *
    Coin.pass (a.word z) (checks G z u v) q

/-- Survival conditional on all questions remains a probability. -/
lemma conditional_bounds (hq : q ∈ Set.Icc (0:ℝ) 1) (z : Sample n X Y) :
    conditional G a S q z ∈ Set.Icc (0:ℝ) 1 := by
  have h (u v) := Coin.pass_bounds _ (checks G z u v) q (a.word_bounds z) hq
  constructor
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (S.corr_isProb.nonneg ..) (h u v).1
  · rw [← S.corr_isProb.sum_eq_one (fun i => (z i).1) (fun i => (z i).2)]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_of_le_one_right (S.corr_isProb.nonneg ..) (h u v).2

/-- Sum of the unnormalized surviving masses after changing one position. -/
def weighted (q : ℝ) :=
  expect (copies n G) fun z => conditional G a S q z * ∑ i, w (z i).1 (z i).2

/-- Evaluate the weighted survival by summing all local weights on the same play. -/
theorem weighted_eq (q : ℝ) :
    weighted G a S w q = playMean G S (fun z u v =>
      Coin.pass (a.word z) (checks G z u v) q * ∑ i, w (z i).1 (z i).2) := by
  simp only [weighted,conditional,playMean,Finset.sum_mul,mul_assoc]

/-- Nonnegative local weights give nonnegative weighted survival. -/
theorem weighted_nn (hq : q ∈ Set.Icc (0:ℝ) 1) (hw : ∀ x y, 0 ≤ w x y) :
    0 ≤ weighted G a S w q := by
  rw [weighted_eq]
  exact playMean_nonneg _ _ fun z u v =>
    mul_nonneg (Coin.pass_bounds _ _ q (a.word_bounds z) hq).1 (sum_nonneg fun _ _ => hw ..)

/-- Exact divisor n since the inspections now act independently by slot. There is no factor
depending on the realized number inspected. -/
theorem paid_covariance (ht : G.total ≠ 0) (hn : 0 < n)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hw : avg G w = 1)
    {σ : ℝ} (hv : avg G (fun x y => (1-w x y)^2) ≤ σ) :
    let p := passed G a S q
    n*(p-weighted G a S w q/n)^2 ≤ σ*(p*(1-p)) := by
  let p := passed G a S q
  have e : expect (copies n G) (fun z => conditional G a S q z *
      fluctuation (fun x y => 1-w x y) univ z) = (n:ℝ)*p-weighted G a S w q := by
    change _ = n * expect (copies n G) (conditional G a S q) - _
    rw [weighted,← expect_scale,← expect_sub]
    congr 1
    funext z
    rw [fluctuation,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  have h := covariance G ht (Nat.zero_le n) w hw hv (fun _ => conditional G a S q)
    (fun _ => conditional_bounds G a S hq)
  simp only [mixed,layer_zero,compl_empty,e,Nat.cast_zero,sub_zero] at h
  have hm : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hm
  change (n:ℝ)*(n*(p-weighted G a S w q/n)^2) ≤ _
  rw [← mul_assoc,← sq,← mul_pow,mul_sub,mul_div_cancel₀ _ hm.ne']
  exact h.trans_eq (by rw [mul_assoc]; rfl)

end MIPStar.GapFormal.ScalePrice
