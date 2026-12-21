import Connes.Weighted.Weight
import Deprecated.Connes.Weighted.Select
import Deprecated.Connes.Cut.Telescope
import Deprecated.Connes.Cut.Common

/-! Declarations formerly in `Connes.Weighted.Weight` that no main theorem uses. -/

/-! Convert the norm-one rectangular input to a right weight with
normalized Hilbert–Schmidt norm one. -/
namespace MIPStar.Connes.Weighted
open AltPort Crown Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d k : ℕ} [NeZero d]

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
