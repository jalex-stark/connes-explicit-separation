import Connes.Phase3Obstruction.BriskShade

/-!
For the final compression we use the rank-scaled rectangular trace
from Weighted.Transport. The trace against any contraction has a
particularly simple bound on positive matrices.
-/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {d n : ℕ}
local notation "tr" => matrixTraceReal 1
local notation "hs" => rectHSNorm 1

theorem gram (X Y : Matrix (Fin d) (Fin n) ℂ) :
    |tr (Xᴴ * Y)| ≤ hs X * hs Y := by
  have e : hs (X-Y)^2 = hs X^2 + hs Y^2 - 2*tr (Xᴴ * Y) := by
    rw [rectHSNorm_sub_sq, matrixTraceReal_gram, matrixTraceReal_gram]
  have a : hs X ≤ hs (X-Y) + hs Y := by
    simpa only [sub_add_cancel] using rectHSNorm_add_le 1 (X-Y) Y
  have b : hs Y ≤ hs (X-Y) + hs X := by
    rw [rectHSNorm_sub_comm]
    simpa only [sub_add_cancel] using rectHSNorm_add_le 1 (Y-X) X
  have c : hs (X-Y) ≤ hs X + hs Y := by
    have h : hs (-Y) = hs Y := by
      simpa only [zero_sub, sub_zero] using rectHSNorm_sub_comm 1 0 Y
    rw [sub_eq_add_neg, ← h]
    exact rectHSNorm_add_le 1 X (-Y)
  apply abs_le.mpr
  constructor
  · linarith only [e,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) c 2]
  · have x : |hs X - hs Y| ≤ hs (X-Y) :=
      abs_le.mpr ⟨by linarith only [b],by linarith only [a]⟩
    have j := pow_le_pow_left₀ (abs_nonneg _) x 2
    rw [sq_abs] at j
    linarith only [e,j]

theorem unit (x : UnitaryMatrix n) : ‖x.val‖ ≤ 1 := matrixOpNorm_unitary_le x

theorem prod {X Y : CMatrix n} (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ 1 :=
  (norm_mul_le X Y).trans ((mul_le_mul x y (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem dual {Z T : CMatrix n} (hz : 0 ≤ Z) (ht : ‖T‖ ≤ 1) :
    |tr (T * Z)| ≤ tr Z := by
  let A := CFC.sqrt Z
  have hA : Aᴴ * A = Z := by
    have h : Aᴴ = A := (CFC.sqrt_nonneg Z).isSelfAdjoint.star_eq
    rw [h]
    exact CFC.sqrt_mul_sqrt_self Z hz
  have e : hs (T * Aᴴ) ≤ hs Aᴴ :=
    (rectHSNorm_mul_le_left 1 T Aᴴ).trans (mul_le_of_le_one_left (rectHSNorm_nonneg _ _) ht)
  rw [← hA,matrixTraceReal_gram,← Matrix.mul_assoc,matrixTraceReal_mul_comm 1 (T * Aᴴ)]
  have b := gram Aᴴ (T * Aᴴ)
  rw [conjTranspose_conjTranspose] at b
  exact b.trans ((mul_le_mul_of_nonneg_left e (rectHSNorm_nonneg _ _)).trans_eq
    (by rw [rectHSNorm_conjTranspose,sq]))

#print axioms dual
end MIPStar.Connes.Phase3Obstruction.Lens
