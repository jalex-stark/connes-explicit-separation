import Connes.Phase3Obstruction.LensTrace

/-! Split the squared displacement of the projection equally between
the two off-diagonal corners. Keep the rank normalization in all
later trace pairings. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {d n : ℕ}
local notation "tr" => matrixTraceReal 1
local notation "hs" => rectHSNorm 1

structure Frame (P : CMatrix d) (F : Matrix (Fin d) (Fin n) ℂ) : Prop where
  proj : IsStarProjection P
  iso : Fᴴ * F = 1
  range : F * Fᴴ = P

def cut (F : Matrix (Fin d) (Fin n) ℂ) (x : UnitaryMatrix d) : CMatrix n := Fᴴ * (x.val * F)
def leak (P : CMatrix d) (F : Matrix (Fin d) (Fin n) ℂ) (x : UnitaryMatrix d) : Matrix (Fin d) (Fin n) ℂ :=
  (1 - P) * (x.val * F)

variable {P : CMatrix d} {F : Matrix (Fin d) (Fin n) ℂ} (g : Frame P F)

namespace Frame
include g

omit g in
theorem mass : tr (1 : CMatrix n) = (n:ℝ) := by
  simp [matrixTraceReal]

theorem unitary (x : UnitaryMatrix d) : (x.val * F)ᴴ * (x.val * F) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc x.valᴴ x.val,
    show x.valᴴ*x.val = 1 from x.prop.1, Matrix.one_mul, g.iso]

theorem reduced (x : UnitaryMatrix d) :
    (cut F x)ᴴ * cut F x = (x.val * F)ᴴ * P * (x.val * F) := by
  rw [cut,conjTranspose_mul,conjTranspose_conjTranspose,← g.range]
  simp only [Matrix.mul_assoc]

theorem gram_le (x : UnitaryMatrix d) : (cut F x)ᴴ * cut F x ≤ 1 := by
  rw [g.reduced,← matrixProjection_compression_gram g.proj]
  exact (matrixProjection_compression_gram_le g.proj (x.val * F)).trans_eq (g.unitary x)

theorem norm_le (x : UnitaryMatrix d) : ‖cut F x‖ ≤ 1 :=
  Block.norm_of_gram (g.gram_le x)

theorem outer (x : UnitaryMatrix d) : hs (leak P F x)^2 = n - tr ((cut F x)ᴴ * cut F x) := by
  rw [leak,← matrixTraceReal_gram,matrixProjection_compression_gram g.proj.one_sub,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,g.unitary,matrixTraceReal_sub,mass,g.reduced]

theorem count (x : UnitaryMatrix d) :
    hs (x.val * P - P * x.val)^2 = 2 * hs (leak P F x)^2 := by
  have a : hs P^2 = (n:ℝ) := by
    rw [←matrixTraceReal_gram,g.proj.isSelfAdjoint.isHermitian.eq,g.proj.isIdempotentElem.eq,
      ← g.range,matrixTraceReal_mul_comm,g.iso,mass]
  have b : tr ((x.val * P)ᴴ * (P * x.val)) = tr ((cut F x)ᴴ * cut F x) := by
    rw [g.reduced,conjTranspose_mul,g.proj.isSelfAdjoint.isHermitian.eq,conjTranspose_mul]
    calc
      _ = tr ((F * Fᴴ) * (x.valᴴ * (P * x.val))) := by rw [g.range,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_assoc,matrixTraceReal_mul_comm];simp only [Matrix.mul_assoc]
  rw [rectHSNorm_sub_sq,b,matrixTraceReal_gram,matrixTraceReal_gram,rectHSNorm_unitary_mul,
    rectHSNorm_mul_unitary,a,g.outer]
  ring

theorem split (x z : UnitaryMatrix d) :
    cut F (x*z) = cut F x * cut F z + (leak P F x⁻¹)ᴴ * leak P F z := by
  have k : (1 - P) * (1 - P) = 1 - P := g.proj.one_sub.isIdempotentElem.eq
  have j : (1 - P)ᴴ = 1 - P := g.proj.one_sub.isSelfAdjoint.isHermitian.eq
  have a : (leak P F x⁻¹)ᴴ * leak P F z = Fᴴ * x.val * (1-P) * (z.val * F) := by
    change ((1-P) * (x.valᴴ * F))ᴴ * ((1-P) * (z.val * F)) = _
    rw [conjTranspose_mul,j,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (1 - P) (1 - P), k]
  have b : cut F x * cut F z = Fᴴ * x.val * P * (z.val * F) := by
    rw [cut,cut,← g.range]
    simp only [Matrix.mul_assoc]
  rw [a,b,← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]
  change Fᴴ * (x.val * z.val * F) = _
  simp only [Matrix.mul_assoc]

end Frame
#print axioms Frame.count
#print axioms Frame.split
end
end MIPStar.Connes.Phase3Obstruction.Lens
