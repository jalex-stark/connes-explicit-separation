import Connes.GapFormal.PlaneNearest

/-! costdirections.tex, eq:contract. Pay a squared deviation on exceptional rows. -/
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

variable {f : Grid F} {r c s t : F → F[X]}

/-- On each incorrect row the transverse approximation must pay a minimum cost (eq:contract). -/
lemma slice_error (q : Fintype.card F = 2^18) (hr : Bounds 14 r)
    (h : Nearest 14 f (cells r))
    (hs : Bounds 14 s) (e : cells s = rev (cells t)) {y : F} (z : r y ≠ s y) :
    ell-rate c t ≤ cost f (rev (cells c)) y := by
  have k : sep F 14 ≤ cost (cells r) (cells s) y := far (hr y) (hs y) z
  have a := cost_tri (cells r) f (cells s) y
  rw [cost_symm (cells r) f] at a
  have b := cost_tri f (rev (cells c)) (cells s) y
  have j := h.le _ (fits_cells hs) y
  rw [e] at k a b j
  linarith only [k,a,b,j,cross_cost c t y,relative q]

/-- Use squared deviations of row costs to pay for exceptional rows (eq:contract). -/
theorem charge (q : Fintype.card F = 2^18) (hr : Bounds 14 r) (h : Nearest 14 f (cells r))
    (hs : Bounds 14 s) (e : cells s = rev (cells t)) (u v : ℝ) (p : 0 ≤ v) :
    rate r s * (2*v*(ell-rate c t-u)-v^2) ≤ dev f (rev (cells c)) u := by
  rw [rate,← Draw.scale']
  apply (μ).mono
  intro y
  by_cases z : r y = s y
  · rw [show cuts r s y = 0 from if_pos z,zero_mul]; exact sq_nonneg _
  rw [show cuts r s y = 1 from if_neg z,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (slice_error (c:=c) q hr h hs e z) p,
    sq_nonneg (cost f (rev (cells c)) y-u-v)]

#print axioms charge
end MIPStar.GapFormal.ScalePrice.Plane
