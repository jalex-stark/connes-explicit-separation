import Connes.GapFormal.PlaneContract

/-! costdirections.tex eq:contract and costprofile.tex eq:asym for degree 459. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

namespace Two
open Plane Polynomial Polynomial.Bivariate
open scoped Polynomial
local notation "μ" => (Draw.uniform F)

/-- Threshold for the degree 459 plane contraction (eq:contract). -/
def cutoff : ℝ := 206/1000
/-- Lower bound on half the raw polynomial separation (eq:contract). -/
def ell : ℝ := 499/1000

/-- The raw threshold is positive (eq:contract). -/
lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
/-- Verify the separation inequality at the raw threshold (eq:contract). -/
lemma ellipse : cutoff+cutoff^2 < ell^2 := by norm_num [cutoff,ell]

/-- Check the locator dimensions for degree 459 (eq:contract). -/
lemma margins : Margin 262144 116654 249036 459 := by constructor <;> norm_num

section
variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The degree and field size give the required relative distance (eq:contract). -/
lemma relative : 2*ell ≤ sep F 459 := by norm_num [sep,ell,q]

/-- The raw small-error case fits the locator dimensions (eq:contract). -/
lemma enough {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by
    norm_num [cutoff] at h
    linarith only [h]
  exact_mod_cast t

/-- Bound the exceptional fraction for the shorter locator dimension (eq:contract). -/
lemma short_side {r s : F → F[X]} (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  have i : (#(exceptional r s):ℝ) ≤ 116654 := by exact_mod_cast h
  norm_num [ell]
  linarith only [i]

end

/-- Combine the scalar exceptional rate inequalities (eq:contract). -/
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

/-- Bound the sum of exceptional fractions for both orientations (eq:contract). -/
lemma sum_small (hr : Bounds 459 r) (hc : Bounds 459 c)
    (hs : Bounds 459 s) (ht : Bounds 459 t) (e : ∀ x y, cells s x y = cells t y x)
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) (j : #(exceptional c t) ≤ 116654) :
    rate r s + rate c t ≤ 2*(ell-cutoff) := by
  refine rate_bound ?_ (short_side q j)
  have i := mul_le_mul_of_nonneg_right (relative q) (add_nonneg (rate_nn r s) (rate_nn c t))
  linarith only [i,separated _ _ hr hs,separated _ _ hc ht,rectangle (r:=r) (c:=c) e,h]

#print axioms rate_bound
#print axioms sum_small

end Two
end MIPStar.GapFormal.ScalePrice.Wide
