import Connes.GapFormal.CorrectSubsets

/-! costdirections.tex. Discarding errors above a threshold decreases the mean. -/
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


/-- Retain exactly the elements with value below or at the threshold (sec:directions). -/
def trim (S : Finset A) (f : A → ℝ) (z : ℝ) := S.filter fun i => f i ≤ z

variable {S : Finset A} {f : A → ℝ} {z : ℝ}

/-- Trimming selects a subset (sec:directions). -/
lemma trim_sub : trim S f z ⊆ S := filter_subset _ _
/-- Every retained element satisfies the threshold (sec:directions). -/
lemma trim_le {i : A} (h : i ∈ trim S f z) : f i ≤ z := (mem_filter.mp h).2

/-- A discarded element strictly exceeds the threshold (sec:directions). -/
lemma outside_trim {i : A} (hi : i ∈ S) (h : i ∉ trim S f z) : z < f i :=
  lt_of_not_ge (fun k => h (mem_filter.mpr ⟨hi,k⟩))

/-- Removing the high values cannot increase the mean (sec:directions). -/
lemma trim_mean (t : (trim S f z).Nonempty) :
    avg (trim S f z) f ≤ avg S f := by
  have s := t.mono trim_sub
  apply le_of_mul_le_mul_left _ (real_size t)
  rw [avg_sum t]
  rcases le_total z (avg S f) with h|h
  · have k := sum_le_sum (s:=trim S f z) fun i hi => (trim_le hi).trans h
    simpa only [sum_const,nsmul_eq_mul] using k
  have k := sum_le_sum_of_subset_of_nonneg (trim_sub (S:=S))
    (f:=fun i => f i - avg S f) (fun i hi ht =>
      sub_nonneg.mpr (h.trans (outside_trim hi ht).le))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,avg_sum s,sub_self] at k
  exact sub_nonpos.mp k

/-- Pay for the discarded count from the total initial mass (sec:directions). -/
lemma trim_size (s : S.Nonempty) (p : ∀ i, 0 ≤ f i) :
    ((#S:ℝ)-#(trim S f z))*z ≤ (#S:ℝ)*avg S f := by
  have k := sum_le_sum (s:=S \ trim S f z) fun i hi =>
    (outside_trim (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).le
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset trim_sub,
    Nat.cast_sub (card_le_card trim_sub)] at k
  rw [avg_sum s]
  exact k.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => p i))

#print axioms trim_mean
#print axioms trim_size
end MIPStar.GapFormal.ScalePrice.Correction
