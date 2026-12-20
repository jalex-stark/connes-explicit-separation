import Connes.GapFormal.CorrectTail

/-! costdirections.tex. An order statistic with both enough entries and enough margin. -/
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

/-- Check the initial numerical inequality for a field of size 262144 (sec:directions). -/
lemma initial_constant :
    (262144:ℝ)*(172/1000) <
      Plane.cutoff*(262144-threshold)-2*unit*(√262144-√(threshold:ℝ)) := by
  have p : √262144 ≤ 512 := by rw [sqrt_le_iff]; norm_num
  have q : (114:ℝ) ≤ √(threshold:ℝ) := le_sqrt_of_sq_le (by norm_num [threshold])
  norm_num [threshold] at q
  unfold threshold Plane.cutoff unit
  push_cast
  linarith only [p,q]

/-- Find a sufficiently late order statistic with the required margin (sec:directions). -/
lemma exists_stat (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i)
    (h : (∑ i ∈ range 262144, g i) < 262144*(172/1000)) :
    ∃ i, threshold ≤ i ∧ i < 262144 ∧ g i ≤ Plane.cutoff-step i := by
  by_contra! e
  have i := telescope g p (n:=262144) (by unfold threshold; omega)
    (fun i hi k => (e i hi k).le)
  push_cast at i
  exact (initial_constant.trans_le i).not_ge h.le

/-- The index count times the squared margin is constant (sec:directions). -/
lemma step_square (i : ℕ) :
    ((i:ℝ)+1)*(step i)^2 = unit^2 := by
  rw [step,div_pow,sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ)+1),mul_div_cancel₀ _ (by positivity)]

#print axioms exists_stat
#print axioms step_square
end MIPStar.GapFormal.ScalePrice.Correction
