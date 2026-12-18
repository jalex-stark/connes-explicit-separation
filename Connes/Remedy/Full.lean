module

public import Connes.Remedy.SelfAdjoint
public import Connes.GyzInterface

/-! Pass to the full matrix algebra without squaring the gap.
Adapted from Gao–Yu–Zhi, ThomGame Analysis, MatrixCheeger
revision 714041680d5a7125d0f475d63241e433fce65713. -/

@[expose] public section
namespace MIPStar.Connes.Remedy

open ThomGame.Analysis Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h : ℕ} [NeZero d]
theorem full (U : Fin h → UnitaryMatrix d) {g : ℝ} (hg : 0 ≤ g)
    (ht : ∀ p : CMatrix d, 0 ≤ p → 2 * p.rank ≤ d →
      g * hsNorm p ^ 2 ≤ matrixCoordinateEnergy U p)
    (X : CMatrix d) :
    g * hsNorm (X - normalizedTrace X • 1) ^ 2 ≤ matrixCoordinateEnergy U X := by
  let A : CMatrix d := realPart X
  let B : CMatrix d := imaginaryPart X
  have hA : IsSelfAdjoint A := (realPart X).property
  have hB : IsSelfAdjoint B := (imaginaryPart X).property
  have hEA := selfadjoint U hg ht hA.isHermitian
  have hEB := selfadjoint U hg ht hB.isHermitian
  rw [normalizedTrace_selfAdjoint_real hA] at hEA
  rw [normalizedTrace_selfAdjoint_real hB] at hEB
  have he : A + Complex.I • B = X := realPart_add_I_smul_imaginaryPart X
  rw [← he, hsNorm_center_selfAdjoint_add_I_smul_sq hA hB,
    matrixCoordinateEnergy_selfAdjoint_add_I_smul U hA hB, mul_add]
  exact add_le_add hEA hEB

end MIPStar.Connes.Remedy
