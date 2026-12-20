import Connes.GapFormal.PlaneBalance

/-! costdirections.tex, eq:contract. One plane, including the large-discrepancy case. -/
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

variable {f g k H J : Grid F} {t u v : ℝ}

/-- Bound the cost of correcting the opposite approximation by its exceptional rate
(eq:contract). -/
lemma cost_of_correct {c r s : F → F[X]} (h : Nearest 14 (rev (cells c)) H)
    (hs : Bounds 14 s) (e : cells s = rev (cells r)) :
    gap (rev (cells c)) H ≤ rate c r := by
  have i := h.mean (fits_cells hs)
  rw [e,gap_rev] at i
  exact i.trans (gap_rate c r)

/-- Control both second corrections on a plane by first-step squared deviations (eq:contract). -/
theorem contract (q : Fintype.card F = 2^18) (g₁ : Nearest 14 f g)
    (k₁ : Nearest 14 (rev f) k) (g₂ : Nearest 14 (rev k) H)
    (k₂ : Nearest 14 (rev g) J) (p : 0 ≤ t) (i : u ≤ cutoff-t) (j : v ≤ cutoff-t) :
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
end MIPStar.GapFormal.ScalePrice.Plane
