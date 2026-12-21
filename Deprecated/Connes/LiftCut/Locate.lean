import Connes.LiftCut.Locate
import Deprecated.Connes.LiftCut.Embed
import Deprecated.Connes.LiftCut.Support

/-! Declarations formerly in `Connes.LiftCut.Locate` that no main theorem uses. -/

/-!
# Locate the polar support in the recovered algebra

Take the trace expectation of the physical left modulus. Use the
truncated inverse inside the algebra to approximate the polar factor
on the chosen final projection. This proof does not estimate the
energy of a discontinuous function of the physical modulus.
-/
namespace MIPStar.Connes.LiftCut

open Matrix AltPort Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

variable {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}
   {M P B : CMatrix n} {u e : ℝ}

theorem approximate (r : ℕ) (hi : Lᴴ*L = 1)
    (he : rectHSNorm r (radius L X - M) ≤ u) (hb : matrixOpNorm B ≤ 1)
    (hp : (4:ℝ) • (B*M) = P) :
    rectHSNorm r (P*phase L X - (4:ℝ) • (B*(L*X))) ≤ 4*u := by
  have hv := Move.small_pi (phase_pi hi X)
  have ht : P*phase L X - (4:ℝ) • (B*(L*X)) =
      (4:ℝ) • (B*((M-radius L X)*phase L X)) := by
    rw [←hp,Matrix.smul_mul,Matrix.sub_mul,radius_phase hi,Matrix.mul_sub,
      Matrix.mul_assoc B M,smul_sub]
  rw [ht,scale,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply ((Move.small_op hb).left r).trans
  apply (hv.right r).trans
  rwa [rectHSNorm_sub_comm]

variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W)

attribute [local instance] Spare.Recovered.pos

end
end MIPStar.Connes.LiftCut
