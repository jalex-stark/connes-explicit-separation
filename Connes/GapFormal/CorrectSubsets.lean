import Connes.GapFormal.CorrectOrdered

/-! costdirections.tex. Conditional means on nonempty finite sets. -/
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


/-- Uniform average on a finite subset (sec:directions). -/
def avg (S : Finset A) (f : A → ℝ) := (∑ i ∈ S, f i)/(#S:ℝ)

/-- The real cardinality of a nonempty subset is positive (sec:directions). -/
lemma real_size {S : Finset A} (h : S.Nonempty) : (0:ℝ) < #S :=
  by exact_mod_cast card_pos.mpr h

/-- Identify the finite subset average with a uniform expectation (sec:directions). -/
lemma avg_eq (S : Finset A) [Nonempty S] (f : A → ℝ) :
    avg S f = (Draw.uniform S).E fun i => f i.val := by
  simp only [avg,Draw.E,Draw.uniform,Fintype.card_coe,← Finset.mul_sum,div_eq_inv_mul]
  exact congrArg _ (Finset.sum_attach S f).symm

/-- Multiplying the average by the cardinality recovers the sum (sec:directions). -/
lemma avg_sum {S : Finset A} (h : S.Nonempty) (f : A → ℝ) :
    (#S:ℝ)*avg S f = ∑ i ∈ S, f i := mul_div_cancel₀ _ (real_size h).ne'

/-- Some member has value at most the subset average (sec:directions). -/
lemma exists_le_avg {S : Finset A} (h : S.Nonempty) (f : A → ℝ) :
    ∃ i ∈ S, f i ≤ avg S f := by
  obtain ⟨i,hi,e⟩ := exists_min_image S f h
  refine ⟨i,hi,(le_div_iff₀ (real_size h)).mpr ?_⟩
  have k := sum_le_sum e
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using k

/-- A nonnegative function has a nonnegative subset average (sec:directions). -/
lemma avg_nn (S : Finset A) {f : A → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg S f := div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)

/-- Averaging over the full set gives the uniform expectation (sec:directions). -/
lemma avg_univ [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg univ f = (Draw.uniform A).E f := by
  simp only [avg,Draw.E,Draw.uniform,card_univ,← Finset.mul_sum,div_eq_inv_mul]

#print axioms avg_eq
#print axioms exists_le_avg
end MIPStar.GapFormal.ScalePrice.Correction
