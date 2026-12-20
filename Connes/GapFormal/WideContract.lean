import Connes.GapFormal.WidePlane

/-! costdirections.tex eq:contract. Paired contraction for the first-game grid. -/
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

section
variable {f : Grid F} {r c s t : F → F[X]}

/-- A wrong raw row forces a transverse error (eq:contract). -/
lemma slice_error (q : Fintype.card F = 2^18) (hr : Bounds 459 r)
    (h : Nearest 459 f (cells r))
    (hs : Bounds 459 s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F 459 ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q]

/-- Charge exceptional raw rows to squared deviations (eq:contract). -/
theorem charge (q : Fintype.card F = 2^18) (hr : Bounds 459 r) (h : Nearest 459 f (cells r))
    (hs : Bounds 459 s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

end

section
variable {x y a₁ b₁ u v t : ℝ}

/-- Combine both orientation costs at the raw separation (eq:contract). -/
lemma balance (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t) (i : 0 ≤ x)
    (j : 0 ≤ y) (g : x+y ≤ 2*(ell-cutoff))
    (e : x*(2*t*(ell-y-u)-t^2) ≤ a₁) (f : y*(2*t*(ell-x-v)-t^2) ≤ b₁) :
    (x+y)*t^2 ≤ a₁+b₁ := by
  have m := mul_nonneg (mul_nonneg p (add_nonneg i j)) (sub_nonneg.mpr g)
  linarith only [m,e,f,mul_nonneg p (sq_nonneg (x-y)),
    mul_nonneg (mul_nonneg i p) (sub_nonneg.mpr k),
    mul_nonneg (mul_nonneg j p) (sub_nonneg.mpr l)]

/-- Cover both unit errors when grid discrepancy is large (eq:contract). -/
lemma large (p : 0 ≤ t) (k : u ≤ cutoff-t) (l : v ≤ cutoff-t)
    (i : (x-u)^2 ≤ a₁) (j : (y-v)^2 ≤ b₁) (h : 2*cutoff ≤ x+y) :
    2*t^2 ≤ a₁+b₁ := by
  have e : 2*t ≤ x-u+(y-v) := by linarith only [k,l,h]
  linarith only [i,j,sq_nonneg (x-u-(y-v)),pow_le_pow_left₀
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p) e 2]

end

section
variable {f g k H J : Grid F} {t u v : ℝ}

/-- Estimate the nearest correction using the exceptional fraction (eq:contract). -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest 459 (rev (cells c)) H)
    (hs : Bounds 459 s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Obtain the plane contraction with the degree 459 margins (eq:contract). -/
theorem contract (q : Fintype.card F = 2^18) (g₁ : Nearest 459 f g)
    (k₁ : Nearest 459 (rev f) k) (g₂ : Nearest 459 (rev k) H)
    (k₂ : Nearest 459 (rev g) J) (p : 0 ≤ t) (i : u ≤ cutoff-t) (j : v ≤ cutoff-t) :
    (gap (rev k) H+gap (rev g) J)*t^2 ≤ dev f (rev k) u+dev (rev f) (rev g) v := by
  rcases le_or_gt (2*cutoff) (gap g (rev k)) with z|z
  · refine le_trans (mul_le_mul_of_nonneg_right (show gap (rev k) H+gap (rev g) J ≤ 2 by
      linarith only [gap_cap (rev k) H,gap_cap (rev g) J]) (sq_nonneg _)) ?_
    apply large p i j (dev_mean f (rev k) u) (dev_mean (rev f) (rev g) v)
    rw [gap_rev,gap_symm f g,add_comm]
    exact z.trans (gap_tri g f _)
  obtain ⟨r,hr,rfl⟩ := represent g₁.fits
  obtain ⟨c,hc,rfl⟩ := represent k₁.fits
  obtain ⟨a,b,ha,hb,e,_,y⟩ := asymmetric hr hc
    (by rw [q]; exact margins) (enough q z)
  have l : cells a = rev (cells b) := funext fun x => funext fun z => e x z
  have w : cells b = rev (cells a) := congrArg rev l.symm
  have m := balance p i j (rate_nn r a) (rate_nn c b) (sum_small q hr hc ha hb e z y)
    (charge q hr g₁ ha l u t p) (charge q hc k₁ hb w v t p)
  rw [add_comm (rate r a)] at m
  exact (mul_le_mul_of_nonneg_right (add_le_add (cost_of_correct g₂ ha l)
    (cost_of_correct k₂ hb w)) (sq_nonneg _)).trans m

#print axioms contract

end

end Two
end MIPStar.GapFormal.ScalePrice.Wide
