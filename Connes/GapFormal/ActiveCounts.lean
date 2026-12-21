import Connes.GapFormal.CoinCharge
import Connes.GapFormal.Outcomes
import Connes.Dinur.InspectLaw

/-! Dinur/paper/costrest.tex eq:inspect. The coin is active with the
posterior probability of the active roles given the visible pair. When it
is active count the failure of the complete comparison at that pair.
Passing all real comparisons implies zero such failures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Finset
open scoped Classical
set_option maxHeartbeats 1000000

/-- The conditional chance of the five active roles (eq:inspect). -/
structure Active (X Y : Type) where
  prob : X → Y → ℝ
  bounds : ∀ x y, prob x y ∈ Set.Icc (0:ℝ) 1

variable {n : ℕ} {X Y A B ι κ : Type} (G : Game X Y A B) (a : Active X Y)

/-- Vector of active probabilities conditioned on the visible questions (eq:inspect). -/
def Active.word (a : Active X Y) (z : Sample n X Y) : Fin n → ℝ :=
  fun i => a.prob (z i).1 (z i).2

/-- Each visible active probability is in the unit interval (eq:inspect). -/
lemma Active.word_bounds (z : Sample n X Y) (i : Fin n) :
    a.word z i ∈ Set.Icc (0:ℝ) 1 := a.bounds _ _

/-- Per-position predicate on the actual answer strings (eq:inspect). -/
def checks (z : Sample n X Y) (u : Fin n → A) (v : Fin n → B) : Fin n → Bool :=
  fun i => G.V (z i).1 (z i).2 (u i) (v i)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (S : Play n X Y A B ι κ)

/-- The joint play average respects pointwise order (eq:inspect). -/
lemma mean_mono {f g : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ}
    (h : ∀ z u v, f z u v ≤ g z u v) : playMean G S f ≤ playMean G S g :=
  expect_mono _ fun z => sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h z u v) (S.corr_isProb.nonneg _ _ _ _)

/-- Move a left scalar outside the joint play average (eq:inspect). -/
lemma mean_scale (c : ℝ) (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    playMean G S (fun z u v => c*f z u v) = c*playMean G S f := by
  simp only [playMean,Finset.mul_sum,mul_left_comm c,Independent.expect]

/-- Subtract observables before or after averaging (eq:inspect). -/
lemma mean_sub (f g : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) :
    playMean G S (fun z u v => f z u v - g z u v) =
      playMean G S f - playMean G S g := by
  simp only [playMean,mul_sub,sum_sub_distrib,expect_sub]

/-- Failure count law shared by every inspection probability q (eq:inspect). -/
def law (j : ℕ) := playMean G S fun z u v =>
  ∑ b : Mask n, if Coin.count b = j then Coin.mass (Coin.failure (a.word z) (checks G z u v)) b
    else 0

/-- Group all active-failure masks by their failure counts (eq:inspect). -/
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

/-- The actual joint play gives a normalized count law supported through n (eq:inspect). -/
theorem law_counts (ht : G.total ≠ 0) : Transfer.Counts n (law G a S) := by
  refine ⟨fun _ _ => playMean_nonneg _ _ fun z u v => sum_nonneg fun b _ => ?_,?_⟩
  · split
    · exact Coin.nonnegative _ _ (a.word_bounds z) b
    · exact le_rfl
  · simpa only [mul_one,Coin.normalize,playMean_one G S ht] using group_law G a S (fun _ => 1)

/-- Winning every comparison implies zero active failures (eq:inspect). -/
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

/-- Averaged survival with Bernoulli inspections of the active trials only (eq:inspect). -/
def passed (q : ℝ) := playMean G S fun z u v =>
  Coin.pass (a.word z) (checks G z u v) q

/-- Average the conditional count-weighted survival mass over the full play (eq:inspect). -/
def rejected (q : ℝ) := playMean G S fun z u v =>
  Coin.loss (a.word z) (checks G z u v) q

/-- The pass statistic of the count law is the observed survival mass (eq:inspect). -/
theorem law_pass (c : Inspect.Row) : c.pass n (law G a S) = passed G a S c.q := by
  rw [Inspect.Row.pass,group_law G a S (fun j => c.q^j)]
  simp only [passed,Coin.pass_failure]

/-- The loss statistic of the count law is the observed weighted failure mass (eq:inspect). -/
theorem law_loss (c : Inspect.Row) : c.loss n (law G a S) = rejected G a S c.q := by
  simp only [Inspect.Row.loss,mul_assoc]
  rw [group_law G a S (fun j => c.q^j * j)]
  simp only [rejected,← mul_assoc,Coin.loss_failure]

end MIPStar.GapFormal.ScalePrice
