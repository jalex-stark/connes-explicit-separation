module

public import Connes.Weighted.Select
public import Connes.Cut.Telescope
public import Connes.Cut.Common

@[expose] public section
/-! Convert the norm-one rectangular input to a right weight with
normalized Hilbert–Schmidt norm one. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d k : ℕ} [NeZero d]

def weight (T : Matrix (Fin d) (Fin k) ℂ) :=
  Real.sqrt d • matrixRectAbs Tᴴ

omit [NeZero d] in
theorem weight_self (T : Matrix (Fin d) (Fin k) ℂ) : IsSelfAdjoint (weight T) := by
  rw [weight, IsSelfAdjoint, star_smul, star_trivial,
    (matrixRectAbs_isHermitian Tᴴ).isSelfAdjoint.star_eq]

theorem scale_raw (A : CMatrix d) : hsNorm (Real.sqrt d • A) = rectHSNorm 1 A := by
  rw [hs_scale, abs_of_nonneg (Real.sqrt_nonneg _), raw_hs]

theorem weight_unit (T : Matrix (Fin d) (Fin k) ℂ) (hT : rectHSNorm 1 T = 1) :
    hsNorm (weight T) = 1 := by
  rw [weight, scale_raw, rectHSNorm_rectAbs, rectHSNorm_conjTranspose, hT]

theorem weight_test (T : Matrix (Fin d) (Fin k) ℂ) (Z : CMatrix d) :
    hsNorm (Z * weight T) = rectHSNorm 1 (Z * T) := by
  rw [weight, mul_smul_comm, scale_raw, Cut.weighted_norm]

theorem weight_move (T : Matrix (Fin d) (Fin k) ℂ)
    (u : UnitaryMatrix d) (v : UnitaryMatrix k) :
    disp u (weight T) ≤ 2 * rectHSNorm 1 (u.val*T - T*v.val) := by
  rw [disp_eq, hsNorm_sub_comm, weight, smul_mul_assoc, mul_smul_comm, ← smul_sub, scale_raw]
  exact (Cut.weighted_comm T u v).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (rectHSNorm_nonneg _ _))

theorem start_of_weight (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ tiny 5600) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ P, Start (first u) P := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*θ :=
    (weight_move _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))
  have hz (i : Fin 41) : WeightedNear (weight T) θ (Crown.read u (words i))
      (target (-1) i) :=
    (weight_test _ (Cut.residual u i)).le.trans (hw i)
  have hdec : Decoded u (weight T) (12*θ) :=
    ⟨fun i => (hx i).trans (by linarith only [hθ]),read_rows (weight_self T) hx hz⟩
  apply hdec.basic.select (weight_self T) (weight_unit T hT)
  exact (show 2048 * (12*θ) ≤ 2^15 * θ by linarith only [hθ]).trans
    ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (tiny_mul (by decide)))

#print axioms start_of_weight
end
end MIPStar.Connes.Weighted
