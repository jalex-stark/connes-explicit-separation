import Connes.GapFormal.PlaneSlice

/-! costlines.tex. Count the two rectangles with exactly one incorrect report. -/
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

/-- Pay for two individual mismatches by their disagreement and the joint error (sec:planes). -/
lemma miss_combined {A : Type} (x y z : A) :
    δ₀ x z + δ₀ y z ≤ δ₀ x y + 2*(δ₀ x z*δ₀ y z) := by
  by_cases h : x = z
  · subst x; rw [miss_swap y z]; simp [Grove.Decode.miss]
  by_cases k : y = z
  · subst y; simp [Grove.Decode.miss]
  have v : δ₀ x z = 1 := if_neg h
  have w : δ₀ y z = 1 := if_neg k
  rw [v,w]
  linarith only [miss_nn x y]

variable {r c s t : F → F[X]} (e : ∀ x y, cells s x y = cells t y x)
include e

omit [Fintype F] in
/-- Apply the two-mismatch bound to one cell using exceptional rows and columns (sec:planes). -/
lemma rectangle_cell (x y : F) :
    δ₀ (cells r x y) (cells s x y) + δ₀ (cells c y x) (cells t y x) ≤
    δ₀ (cells r x y) (cells c y x) + 2*(cuts r s y * cuts c t x) := by
  have k := mul_le_mul (cell_le r s x y) (cell_le c t y x) (miss_nn _ _) (miss_nn _ _)
  rw [e] at k ⊢
  exact (miss_combined _ _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left k (by norm_num)))

/-- Average the rectangle estimate over independent grid coordinates (sec:planes). -/
lemma rectangle :
    gap (cells r) (cells s)+gap (cells c) (cells t) ≤
    gap (cells r) (rev (cells c))+2*(rate r s*rate c t) := by
  have h := (μ).mono fun y => (μ).mono fun x =>
    rectangle_cell (r:=r) (c:=c) e x y
  simp only [Draw.add,Draw.scale,Draw.scale'] at h
  rw [← gap_rev (cells c) (cells t)]
  exact h

#print axioms rectangle
end MIPStar.GapFormal.ScalePrice.Plane
