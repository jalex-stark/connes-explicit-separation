import Connes.GapFormal.FactorsTests

/-! Averages over a full play, before inspecting any of its positions. -/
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

/-- Integrate a function of the complete outcome, before sampling test positions (eq:countbound). -/
def playMean (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) : ℝ :=
  expect (copies n G) fun z => ∑ u, ∑ v, S.corr (fun i => (z i).1) (fun i => (z i).2) u v * f z u v

/-- A nonnegative observable has nonnegative average over the full play (eq:countbound). -/
lemma playMean_nonneg {f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ}
    (h : ∀ z u v, 0 ≤ f z u v) : 0 ≤ playMean G S f :=
  sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => G.μ_nonneg _ _)
    (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (S.corr_isProb.nonneg _ _ _ _) (h z u v))

/-- The joint play has unit mass on a normalized game (eq:countbound). -/
lemma playMean_one (ht : G.total ≠ 0) : playMean G S (fun _ _ _ => 1) = 1 := by
  simp only [playMean, mul_one, S.corr_isProb.sum_eq_one, expect_const (copies n G) (fun _ => ht)]

/-- Move a fixed scalar inside the full play average (eq:countbound). -/
lemma playMean_scale (f : Sample n X Y → (Fin n → A) → (Fin n → B) → ℝ) (a : ℝ) :
    playMean G S f * a = playMean G S (fun z u v => f z u v * a) := by
  simp only [playMean, Independent.expect, Finset.sum_mul, mul_assoc]

/-- Sum observables before or after averaging the play (eq:countbound). -/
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
