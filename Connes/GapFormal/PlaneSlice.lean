import Connes.GapFormal.PlaneDistance

/-! costdirections.tex, eq:contract. Pay at most one on each exceptional slice. -/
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

variable (r s : F → F[X])

omit [Fintype F] in
/-- A cell discrepancy requires different row polynomials (eq:contract). -/
lemma cell_le (x y : F) : δ₀ (cells r x y) (cells s x y) ≤ cuts r s y := by
  by_cases h : r y = s y
  · simp [cells,cuts,Grove.Decode.miss,h]
  have e : cuts r s y = 1 := if_neg h
  rw [e]
  exact miss_cap _ _

/-- Grid disagreement is at most the exceptional row rate (eq:contract). -/
lemma gap_rate : gap (cells r) (cells s) ≤ rate r s :=
  (μ).mono fun y => ((μ).mono fun x => cell_le r s x y).trans ((μ).const _).le

/-- Bound any transverse slice cost by the exceptional row rate (eq:contract). -/
lemma cross_cost (y : F) :
    cost (rev (cells r)) (rev (cells s)) y ≤ rate r s :=
  (μ).mono fun x => cell_le r s y x

/-- Charge differing row rates to grid discrepancy through relative distance (eq:contract). -/
lemma separated (hr : Bounds d r) (hs : Bounds d s) :
    sep F d * rate r s ≤ gap (cells r) (cells s) := by
  rw [rate,← Draw.scale]
  exact (μ).mono (separation hr hs)

#print axioms gap_rate
#print axioms cross_cost
end MIPStar.GapFormal.ScalePrice.Plane
