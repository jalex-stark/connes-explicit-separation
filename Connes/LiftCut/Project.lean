module

public import Connes.LiftCut.Locate
public import Connes.LiftCut.Complete

@[expose] public section
/-!
# Project the polar factor into the recovered algebra

The original initial projection is allowed to change. The final
projection of the comparison is an actual projection in the recovered
algebra, and the matrix approximating the comparison uses a contraction
of that same algebra.
-/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

open Relax (size inclusion widen_pi widen_range)

variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W) {X : Matrix (Fin m) (Fin d) ℂ} {u e : ℝ}

theorem into (r : ℕ) {L : Matrix (Fin m) (Fin d) ℂ} {Z : Matrix (Fin m) (Fin n) ℂ}
    (hz : IsStarProjection (Zᴴ * Z)) {P : CMatrix m} (hf : Z * Zᴴ = P)
    (he : rectHSNorm r ((1-L*Lᴴ)*P) ≤ u) :
    rectHSNorm r (Z-L*(Lᴴ*Z)) ≤ u := by
  have h : (1-L*Lᴴ)*P*Z = Z-L*(Lᴴ*Z) := by
    rw [←hf,Matrix.mul_assoc,Matrix.mul_assoc Z,matrixPartialIsometry_mul_initial hz,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  rw [←h]
  exact ((Move.small_pi hz).right r).trans he

end
end MIPStar.Connes.LiftCut
