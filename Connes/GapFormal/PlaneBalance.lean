import Connes.GapFormal.PlaneCharge

/-! costdirections.tex. Completing the pair of scalar deviation estimates. -/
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

variable {x y a₁ b₁ u v t : ℝ}

/-- Combine the two orientation bounds under the small-rate condition (sec:directions). -/
lemma balance (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t) (i : 0 ≤ x)
    (j : 0 ≤ y) (g : x+y ≤ 2*(ell-cutoff))
    (e : x*(2*t*(ell-y-u)-t^2) ≤ a₁) (f : y*(2*t*(ell-x-v)-t^2) ≤ b₁) :
    (x+y)*t^2 ≤ a₁+b₁ := by
  have m := mul_nonneg (mul_nonneg p (add_nonneg i j)) (sub_nonneg.mpr g)
  linarith only [m,e,f,mul_nonneg p (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg i p) (sub_nonneg.mpr k),
    mul_nonneg (mul_nonneg j p) (sub_nonneg.mpr l)]

/-- Cover both possible unit errors in the large-discrepancy case (sec:directions). -/
lemma large (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t)
    (i : (x-u)^2 ≤ a₁) (j : (y-v)^2 ≤ b₁) (h : 2*cutoff ≤ x+y) :
    2*t^2 ≤ a₁+b₁ := by
  have e : 2*t ≤ x-u+(y-v) := by linarith only [k,l,h]
  linarith only [i,j,sq_nonneg (x-u-(y-v)),pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p) e 2]

#print axioms balance
#print axioms large
end MIPStar.GapFormal.ScalePrice.Plane
