module

public import Connes.Padding.Slot
public import Connes.Move.Gram

@[expose] public section
/-! Metric identities for the initial and enlarged matrix spaces. -/
namespace MIPStar.Connes.Padding

open Matrix ThomGame.Analysis Bands
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m : ℕ} {J : Type} [Fintype J]

theorem small : Move.Small (L m J) := Move.small_pi (by rw [basic]; exact .one _)

theorem lift_norm {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (lift (J := J) X) ≤ 1 := small.push hx

theorem pull_norm {Y : Big m J} (hy : matrixOpNorm Y ≤ 1) : matrixOpNorm (pull Y) ≤ 1 := by
  rw [crop]
  exact ((small.adj.mul (Move.small_op hy)).mul small).op

theorem original (X : CMatrix m) : matrixTraceReal m X = mass X :=
  (normalizedTrace_re X).symm

theorem lift_trace (X : CMatrix m) : matrixTraceReal m (lift (J := J) X) = mass X := by
  rw [push,matrixTraceReal_mul_comm,← Matrix.mul_assoc,basic,Matrix.one_mul,original]

theorem lift_hs (X : CMatrix m) : rectHSNorm m (lift (J := J) X) = hsNorm X := by
  apply (sq_eq_sq₀ (rectHSNorm_nonneg _ _) (hsNorm_nonneg _)).mp
  rw [← matrixTraceReal_gram,← Matrix.star_eq_conjTranspose,← lift_star,← lift_mul,
    lift_trace,Bands.gram]

theorem cross (Y : Big m J) (X : CMatrix m) :
    matrixTraceReal m (Yᴴ*lift X) = matrixTraceReal m ((pull Y)ᴴ*X) := by
  rw [push,← Matrix.mul_assoc,matrixTraceReal_mul_comm _ _ (L m J)ᴴ,crop,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem split (Y : Big m J) :
    rectHSNorm m (Y-lift (pull Y))^2 = rectHSNorm m Y^2 - hsNorm (pull Y)^2 := by
  rw [rectHSNorm_sub_sq,matrixTraceReal_gram,matrixTraceReal_gram,cross,matrixTraceReal_gram,
    lift_hs,rectHSNorm_eq_hsNorm]
  ring

theorem pull_error (Y : Big m J) :
    hsNorm (pull Y)^2 ≤ rectHSNorm m Y^2 := by
  linarith only [split Y,sq_nonneg (rectHSNorm m (Y-lift (pull Y)))]

end
end MIPStar.Connes.Padding
