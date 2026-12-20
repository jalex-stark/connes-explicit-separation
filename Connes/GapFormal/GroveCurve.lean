import Connes.GapFormal.DualSpectrum

/-! Dinur/paper/costgrove.tex eq:larger. The two scalar branches
of m, with exact rational constants. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- Larger of the two scalar retention branches (eq:larger). -/
def retention (z : ℝ) := max (51/100*(1/2+z^2)) (2-1/z)

variable {z : ℝ} (l : 1/2 ≤ z) (u : z ≤ 1)

include l u

/-- Retention dominates squared success on the dual spectrum (eq:larger). -/
lemma retain_lower : z^2 ≤ retention z := by
  unfold retention
  by_cases h : z ≤ 2/3
  · exact le_max_of_le_left (by nlinarith)
  refine le_max_of_le_right ?_
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr u) (show 0 ≤ z^2+z-1 by nlinarith)]

/-- Retention stays below the dual eigenvalue (eq:larger). -/
lemma retain_cap : retention z ≤ z := by
  apply max_le
  · nlinarith
  rw [sub_le_comm,le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (z-1)]

/-- Control the excess over squared success by the cubic term (eq:larger). -/
theorem retain_gap : retention z - z^2 ≤ 106/100 * (z^2*(1-z)) := by
  rw [sub_le_iff_le_add]
  apply max_le
  · have h : 0 ≤ -106*z^2+102*z+51 := by nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) h]
  · rw [sub_le_comm,le_div_iff₀ (by linarith)]
    have h := mul_nonneg (pow_nonneg (sub_nonneg.mpr u) 3)
      (show 0 ≤ 1+z by linarith)
    nlinarith only [h,mul_nonneg (pow_nonneg (show 0 ≤ z by linarith) 3) (sub_nonneg.mpr u)]

omit l u in
/-- The residual branch is bounded by the reciprocal minus one (eq:larger). -/
lemma residual_cap : 1-retention z ≤ 1/z-1 := by
  linarith only [le_max_right (51/100*(1/2+z^2)) (2-1/z),
    show retention z = max (51/100*(1/2+z^2)) (2-1/z) from rfl]

#print axioms retain_lower
#print axioms retain_cap
#print axioms retain_gap
end Grove
end MIPStar.GapFormal.ScalePrice
