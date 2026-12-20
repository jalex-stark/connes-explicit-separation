import Connes.GapFormal.PlaneGrid

/-! costlines.tex. Uniform rates of grid and slice disagreement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

open Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- Express uniform mismatch as the fraction of disagreeing inputs (sec:planes). -/
lemma card_miss {A B : Type} [Fintype A] [Nonempty A] [DecidableEq B] (f g : A → B) :
    (Draw.uniform A).E (fun x => δ₀ (f x) (g x)) =
      (#{x | f x ≠ g x} : ℝ) / Fintype.card A := by
  have k (x : A) : δ₀ (f x) (g x) = if f x ≠ g x then 1 else 0 := by
    by_cases h : f x = g x <;> simp [Grove.Decode.miss,h]
  simp only [Draw.E,Draw.uniform,k,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]

/-- Compute the grid discrepancy from the number of bad cells (sec:planes). -/
lemma bad_rate (r c : F → F[X]) :
    gap (cells r) (rev (cells c)) = (#(bad r c):ℝ) / (Fintype.card F:ℝ)^2 := by
  have i := card_miss (fun z : F × F => (r z.2).eval z.1)
    (fun z => (c z.1).eval z.2)
  rw [uniform_prod,Fintype.card_prod,Nat.cast_mul,← pow_two,Draw.flip] at i
  exact i

/-- Compute the differing row rate from the exceptional set (sec:planes). -/
lemma rate_eq (r s : F → F[X]) :
    rate r s = (#(exceptional r s):ℝ)/Fintype.card F := card_miss r s

/-- The exceptional row rate is nonnegative (sec:planes). -/
lemma rate_nn (r s : F → F[X]) : 0 ≤ rate r s := (μ).nn fun _ => miss_nn _ _

#print axioms bad_rate
#print axioms rate_eq
end MIPStar.GapFormal.ScalePrice.Plane
