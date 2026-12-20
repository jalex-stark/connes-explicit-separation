import Connes.GapFormal.GroveSquares
import Connes.GapFormal.SupportFactor

/-! Dinur/paper/costgrove.tex, opposite mean. The factor four
charge for the successful-label term in the compressed action. -/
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

variable {X W : Op ι}

/-- Quadratic upper bound in the label failure (sec:grove). -/
def quadratic (X : Op ι) := (3:ℝ) • X - (2:ℝ) • X^2

/-- Charge the compressed quadratic to four times the failure (sec:grove). -/
theorem four (h : 0 ≤ X) (w : 0 ≤ W) (k : W ≤ (2:ℝ) • X) :
    (1-W)*quadratic X*(1-W) ≤ (4:ℝ) • X := by
  obtain ⟨V,he,hv⟩ := factor h w k
  have a := two_squares h (root h) V
  have b : Vᴴ*root h = W := by
    simpa only [conjTranspose_mul,root_star,w.posSemidef.isHermitian.eq] using
      congrArg Matrix.conjTranspose he
  have c : root h-X*V = root h*(1-W) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    exact congrArg (root h - ·) (by rw [← he,← Matrix.mul_assoc,root_sq])
  dsimp only at a
  rw [c,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    w.posSemidef.isHermitian.eq,root_star,he,b,root_sq] at a
  have y : (1-W)*root h*(root h*(1-W)) = (1-W)*X*(1-W) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (1-W) (root h),root_sq]
  have z : (1-W)*root h*X*(root h*(1-W)) = (1-W)*X^2*(1-W) := by
    rw [← Matrix.mul_assoc,pow_two]
    conv_lhs => arg 1; arg 1; arg 2; rw [← root_sq h]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (1-W) (root h),root_sq,Matrix.mul_assoc _ (root h) (root h),root_sq]
  rw [y,z,add_assoc _ W W,← two_smul ℝ,add_sub_assoc] at a
  rw [quadratic,Matrix.mul_sub (1-W),Matrix.sub_mul _ _ (1-W),Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hv)).trans a

#print axioms four
end Grove
end MIPStar.GapFormal.ScalePrice
