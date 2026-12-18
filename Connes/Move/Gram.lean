module

public import Connes.Move.Pad
public import Connes.Block.Corners
public import Connes.GyzInterface

@[expose] public section
/-! Rectangular contractions for FINITE2.md §7. We use the two Gram inequalities
to avoid any choice of norm on a rectangular matrix. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d m n : ℕ}

/-- A contraction between two coordinate spaces. -/
structure Small (X : Matrix (Fin m) (Fin d) ℂ) : Prop where
  initial : Xᴴ * X ≤ 1
  final : X * Xᴴ ≤ 1

theorem small_pi {Z : Matrix (Fin m) (Fin d) ℂ} (hz : IsStarProjection (Zᴴ * Z)) :
    Small Z := ⟨hz.le_one,(matrixPartialIsometry_final_projection hz).le_one⟩

theorem small_op {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) : Small X := by
  refine ⟨Block.gram_le hx,?_⟩
  have h := Block.gram_le (Block.hadj hx)
  rwa [conjTranspose_conjTranspose] at h

theorem Small.op {X : CMatrix d} (hx : Small X) : matrixOpNorm X ≤ 1 :=
  Block.norm_of_gram hx.initial

theorem Small.adj {X : Matrix (Fin m) (Fin d) ℂ} (hx : Small X) : Small Xᴴ := by
  constructor <;> rw [conjTranspose_conjTranspose]
  · exact hx.final
  · exact hx.initial

theorem gram_prod {X : Matrix (Fin n) (Fin m) ℂ} {Y : Matrix (Fin m) (Fin d) ℂ}
    (hx : Xᴴ * X ≤ 1) (hy : Yᴴ * Y ≤ 1) : (X*Y)ᴴ * (X*Y) ≤ 1 := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hx)).conjTranspose_mul_mul_same Y
  refine le_trans ?_ hy
  apply sub_nonneg.mp
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conjTranspose_mul,
    Matrix.mul_assoc] using h.nonneg

theorem Small.mul {X : Matrix (Fin n) (Fin m) ℂ} {Y : Matrix (Fin m) (Fin d) ℂ}
    (hx : Small X) (hy : Small Y) : Small (X*Y) := by
  refine ⟨gram_prod hx.initial hy.initial,?_⟩
  have h := gram_prod hy.adj.initial hx.adj.initial
  rwa [← conjTranspose_mul,conjTranspose_conjTranspose] at h

theorem Small.right {X : Matrix (Fin n) (Fin m) ℂ} {Y : Matrix (Fin m) (Fin d) ℂ}
    (r : ℕ) (hy : Small Y) : rectHSNorm r (X*Y) ≤ rectHSNorm r X :=
  (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
    (rectHSNorm_mul_sq_le_of_final_le_one r X hy.final)

theorem Small.left {X : Matrix (Fin n) (Fin m) ℂ} {Y : Matrix (Fin m) (Fin d) ℂ}
    (r : ℕ) (hx : Small X) : rectHSNorm r (X*Y) ≤ rectHSNorm r Y := by
  rw [← rectHSNorm_conjTranspose,conjTranspose_mul,← rectHSNorm_conjTranspose r Y]
  exact hx.adj.right r

theorem Small.push {Z : Matrix (Fin m) (Fin d) ℂ} (hz : Small Z)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) : matrixOpNorm (Z * X * Zᴴ) ≤ 1 :=
  ((hz.mul (small_op hx)).mul hz.adj).op

theorem Small.shrink {Z : Matrix (Fin m) (Fin d) ℂ} (hz : Small Z) (r : ℕ)
    (X : CMatrix d) : rectHSNorm r (Z * X * Zᴴ) ≤ rectHSNorm r X :=
  (hz.adj.right r).trans (hz.left r)

#print axioms Small.shrink
#print axioms Small.push

end
end MIPStar.Connes.Move
