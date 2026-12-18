module

public import Connes.Twins.Normalize
public import Connes.TerminalData

@[expose] public section
/-! TERMINAL §9. Conversion between the two normalizations of condition
(16) using the actual trace coverage of the stacked partial isometry. -/

namespace MIPStar.Connes.Terminal

open ThomGame.Analysis Matrix
open Twins (scale_hs scale_root)
open Stack (dimension_lower)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {r : Plan} {d m n h : ℕ} [NeZero d]

set_option exponentiation.threshold 256

/-- Condition (16) with original normalization, for each contraction separately. -/
def ScaledSmooth (r : Plan) (d : ℕ) (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    rectHSNorm d (X - Y) ≤ 256 * Real.sqrt (matrixIntertwiningEnergy d W W X) +
      (256*r.e+r.f) ∧
    Real.sqrt (matrixIntertwiningEnergy d W W Y) ≤ r.e+r.f

theorem normalize (hr : r.Valid) [NeZero m] {W : Fin h → UnitaryMatrix m}
    (hd : Real.sqrt d ≤ 2 * Real.sqrt m) (hs : ScaledSmooth r d W) :
    Normal r.p r.w r.o W := by
  intro X hx
  obtain ⟨Y, hy, hdist, he⟩ := hs X hx
  have hp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hn := Real.sqrt_nonneg (d : ℝ)
  refine ⟨Y, hy, ?_, ?_⟩
  · have ht := mul_le_mul_of_nonneg_left hdist hn
    rw [scale_hs, mul_add, mul_left_comm (Real.sqrt d) 256, scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    have hb := mul_le_mul_of_nonneg_left hr.buffer hp.le
    have hc := mul_le_mul_of_nonneg_right hr.factor
      (mul_nonneg hp.le (Real.sqrt_nonneg (matrixCoordinateEnergy W X)))
    linarith only [ht,hb,hc,mul_le_mul_of_nonneg_right hd hr.distnonneg]
  · have ht := mul_le_mul_of_nonneg_left he hn
    rw [scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [ht,mul_le_mul_of_nonneg_left hr.output hp.le,
      mul_le_mul_of_nonneg_right hd hr.outnonneg]

#print axioms normalize

end MIPStar.Connes.Terminal
