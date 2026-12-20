import Connes.GapFormal.PlaneThreshold

/-! costdirections.tex, eq:contract. Both exceptional lists together. -/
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

/-- Bound the sum of the two rates from the rectangle inequality (eq:contract). -/
lemma rate_bound {x y : ℝ} (h : 2*ell*(x+y)-2*(x*y) ≤ 2*cutoff) (k : y ≤ ell) :
    x+y ≤ 2*(ell-cutoff) := by
  have p : x < ell := by
    by_contra! z
    linarith only [h,ellipse,sq_nonneg cutoff,mul_nonneg
      (sub_nonneg.mpr z) (sub_nonneg.mpr k)]
  by_contra! z
  have i : 0 ≤ ell-(x+y)/2 := by linarith only [k,p]
  have j : ell-(x+y)/2 ≤ cutoff := by linarith only [z]
  linarith only [h,ellipse,sq_nonneg (x-y),pow_le_pow_left₀ i j 2]

variable {r s c t : F → F[X]} (q : Fintype.card F = 2^18)
include q

/-- Control both lists of exceptional slices simultaneously (eq:contract). -/
lemma sum_small (hr : Bounds 14 r) (hc : Bounds 14 c)
    (hs : Bounds 14 s) (ht : Bounds 14 t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cutoff) := by
  refine rate_bound ?_ (short_side q j)
  have i := mul_le_mul_of_nonneg_right (relative q) (add_nonneg (rate_nn r s) (rate_nn c t))
  linarith only [i,separated _ _ hr hs,separated _ _ hc ht,rectangle (r:=r) (c:=c) e,h]

#print axioms rate_bound
#print axioms sum_small
end MIPStar.GapFormal.ScalePrice.Plane
