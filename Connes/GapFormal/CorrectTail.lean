import Connes.GapFormal.CorrectSet

/-! costdirections.tex, keeping enough directions. Telescope a bound on order statistics. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


open Real

/-- Lowest index considered in the order statistic argument (sec:directions). -/
def threshold : ℕ := 13107
/-- Numerator of the square root margin for direction selection (sec:directions). -/
def unit : ℝ := 8064/1000
/-- Required margin at a particular sorted index (sec:directions). -/
def step (i : ℕ) := unit / √((i:ℝ)+1)

/-- The margin numerator is positive (sec:directions). -/
lemma unit_pos : 0 < unit := by norm_num [unit]

/-- Each required margin is positive (sec:directions). -/
lemma step_pos (i : ℕ) : 0 < step i := div_pos unit_pos (by positivity)

/-- Control the required margin by an increment of the square root (sec:directions). -/
lemma root_inc (i : ℕ) :
    step i ≤ 2*unit*(√((i:ℝ)+1)-√(i:ℝ)) := by
  have a : (0:ℝ) < (i:ℝ)+1 := by positivity
  have k : 1 ≤ 2*(√((i:ℝ)+1)-√(i:ℝ))*√((i:ℝ)+1) := by
    linarith only [Real.sq_sqrt a.le,Real.sq_sqrt (by positivity : (0:ℝ) ≤ i),
      sq_nonneg (√((i:ℝ)+1)-√(i:ℝ))]
  unfold step
  apply (div_le_iff₀ (Real.sqrt_pos.mpr a)).mpr
  linarith only [mul_le_mul_of_nonneg_left k unit_pos.le]

/-- Sum the square root increments over the ordered tail (sec:directions). -/
lemma telescope (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i) {n : ℕ}
    (h : threshold ≤ n) (k : ∀ i, threshold ≤ i → i < n → Plane.cutoff-step i ≤ g i) :
    Plane.cutoff*((n:ℝ)-threshold)-2*unit*(√(n:ℝ)-√(threshold:ℝ)) ≤
      ∑ i ∈ range n, g i := by
  induction n, h using Nat.le_induction with
  | base =>
    simp only [sub_self,mul_zero]
    exact sum_nonneg fun i _ => p i
  | succ n h ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih (fun i hi t => k i hi (by omega)),root_inc n,k n h (by omega)]

#print axioms telescope
end MIPStar.GapFormal.ScalePrice.Correction
