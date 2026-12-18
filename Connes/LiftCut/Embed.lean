module

public import Connes.LiftCut.Rect
public import Connes.GyzInterface

@[expose] public section
/-! The polar support and the left modulus under physical enlargement. -/
namespace MIPStar.Connes.LiftCut

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

def radius (L : Matrix (Fin n) (Fin m) ℂ) (X : Matrix (Fin m) (Fin d) ℂ) :=
  L * matrixRectAbs Xᴴ * Lᴴ

def phase (L : Matrix (Fin n) (Fin m) ℂ) (X : Matrix (Fin m) (Fin d) ℂ) :=
  L * matrixRectPolar X

variable {L : Matrix (Fin n) (Fin m) ℂ} {X : Matrix (Fin m) (Fin d) ℂ}

theorem radius_nonneg (L : Matrix (Fin n) (Fin m) ℂ) (X : Matrix (Fin m) (Fin d) ℂ) :
    0 ≤ radius L X :=
  ((Matrix.nonneg_iff_posSemidef.mp (matrixRectAbs_nonneg Xᴴ)).mul_mul_conjTranspose_same L).nonneg

theorem abs_small (hx : Move.Small X) : matrixOpNorm (matrixRectAbs Xᴴ) ≤ 1 := by
  apply Block.norm_of_gram
  rw [(matrixRectAbs_isHermitian _).eq,matrixRectAbs_mul_self,conjTranspose_conjTranspose]
  exact hx.final

theorem radius_le (hl : Move.Small L) (hx : Move.Small X) : radius L X ≤ 1 := by
  have h := hl.push (abs_small hx)
  letI : CStarAlgebra (CMatrix n) := {}
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (radius_nonneg L X)).mp h

theorem cancel {k : ℕ} (hi : Lᴴ*L = 1) (C : Matrix (Fin m) (Fin k) ℂ) :
    Lᴴ * (L*C) = C := by rw [←Matrix.mul_assoc,hi,Matrix.one_mul]

theorem phase_pi (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    IsStarProjection ((phase L X)ᴴ * phase L X) := by
  rw [phase,conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc _ _ L,hi,Matrix.mul_one]
  exact matrixRectPolar_initial_projection _

theorem phase_trace [NeZero d] (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixTraceReal d (phase L X * (phase L X)ᴴ) ≤ 1 := by
  rw [matrixTraceReal_mul_comm]
  exact (matrixTraceReal_mono d (phase_pi hi X).le_one).trans_eq (Move.trace_one d)

theorem radius_trace (r : ℕ) (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixTraceReal r (radius L X) = matrixTraceReal r (matrixRectAbs Xᴴ) := by
  rw [radius,matrixTraceReal_mul_comm,←Matrix.mul_assoc,hi,Matrix.one_mul]

theorem radius_support (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    phase L X * (phase L X)ᴴ * radius L X = radius L X := by
  rw [phase,radius,conjTranspose_mul,←Matrix.mul_assoc _ (matrixRectPolar X)ᴴ,Matrix.mul_assoc L (matrixRectPolar X),
    matrixRectPolar_final]
  simp only [Matrix.mul_assoc,cancel hi]
  rw [←Matrix.mul_assoc (matrixRealSupport _),matrixRealSupport_mul (matrixRectAbs_isHermitian _)]

theorem radius_image (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    L*Lᴴ * radius L X = radius L X := by
  simp only [radius,Matrix.mul_assoc,cancel hi]

theorem radius_phase (hi : Lᴴ*L = 1) (X : Matrix (Fin m) (Fin d) ℂ) :
    radius L X * phase L X = L*X := by
  have he := congrArg Matrix.conjTranspose (matrixRectPolar_mul_abs Xᴴ)
  simp only [Matrix.conjTranspose_mul, (matrixRectAbs_isHermitian Xᴴ).eq,
    matrixRectPolar_conjTranspose, Matrix.conjTranspose_conjTranspose] at he
  simp only [phase,radius,Matrix.mul_assoc,cancel hi,he]

end
end MIPStar.Connes.LiftCut
