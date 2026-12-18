module

public import Connes.Twins.Blocks
public import Connes.Restack.Rows

@[expose] public section
/-! FINITE2 §5. The sum of energies over all rectangles is exactly the
energy for the amplified action. Every norm uses the original denominator d. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix Finset Refine
open Twins (liftAction amp norm_blocks energy_blocks block_sub block_amp two_signs)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

variable {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

/-- The original inclusion energies add exactly under the amplified action. -/
theorem liftJ_energy (R : Pruned C m) :
    matrixIntertwiningEnergy d R.v (liftAction n U) (liftJ R) ≤ (1 / 2 : ℝ)^373 := by
  have he := matrixIntertwiningEnergy_blockColumn d R.v (κ := fun _ : Fin n => Fin d)
    (fun k _ => U k) R.J
  exact he.trans_le R.energy

/-- Apply the two sign lists to the matrix of rectangles. -/
theorem lifted_estimate [NeZero d] (R : Pruned C m)
    {T : CMatrix d →ₗ[ℂ] CMatrix d} {κ β : ℝ} (hc : FiniteUCPDefectControl U T κ β)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    let B := liftJ R * X * (liftJ R)ᴴ
    let Z := amp n T B
    let u := liftAction n U
    rectHSNorm d (B - Z) ≤ (Real.sqrt κ)⁻¹ * Real.sqrt (matrixIntertwiningEnergy d u u B) +
      ((1 / 2 : ℝ)^59)⁻¹ * β ∧
    Real.sqrt (matrixIntertwiningEnergy d u u Z) ≤ ((1 / 2 : ℝ)^59)⁻¹ * β := by
  dsimp only
  rw [← Real.sqrt_sq (rectHSNorm_nonneg d _), norm_blocks, energy_blocks, energy_blocks]
  simp only [block_sub, block_amp]
  exact two_signs hc (by positivity) _ (signed_bound R X hx)

#print axioms liftJ_energy
#print axioms lifted_estimate

end MIPStar.Connes.Restack
