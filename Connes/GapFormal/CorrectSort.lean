import Connes.GapFormal.CorrectStatistic

/-! costdirections.tex. Increasing order and size of the sublevel set. -/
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


variable [Fintype A] (e : A → ℝ)

/-- List the errors in increasing order (sec:directions). -/
def increasing := order (fun j => -e j)

/-- Read the error at a natural rank and extend by zero past the end (sec:directions). -/
def stat (i : ℕ) := if h : i < Fintype.card A then e (increasing e ⟨i,h⟩) else 0

/-- Sorted errors are nonnegative (sec:directions). -/
lemma stat_nn (p : ∀ i, 0 ≤ e i) (i : ℕ) : 0 ≤ stat e i := by
  unfold stat
  split
  · exact p _
  · exact le_rfl

/-- Summing the sorted errors recovers the original sum (sec:directions). -/
lemma sum_stat : ∑ i ∈ range (Fintype.card A), stat e i = ∑ i, e i := by
  rw [← Fin.sum_univ_eq_sum_range,← (increasing e).sum_comp e]
  exact sum_congr rfl fun j _ => dif_pos j.isLt

/-- A small order statistic guarantees enough elements below the threshold (sec:directions). -/
lemma large_trim (i : ℕ) (h : i < Fintype.card A) {z : ℝ} (k : stat e i ≤ z) :
    i+1 ≤ #(trim univ e z) := by
  let j : Rank A := ⟨i,h⟩
  have g : (Iic j).image (increasing e) ⊆ trim univ e z := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have m : -e (increasing e j) ≤ -e (increasing e b) :=
      desc (fun r => -e r) (mem_Iic.mp hb)
    rw [stat,dif_pos h] at k
    exact mem_filter.mpr ⟨mem_univ _, (neg_le_neg_iff.mp m).trans k⟩
  have t := card_le_card g
  rw [card_image_of_injective _ (increasing e).injective,Fin.card_Iic] at t
  exact t

#print axioms sum_stat
#print axioms large_trim
end MIPStar.GapFormal.ScalePrice.Correction
