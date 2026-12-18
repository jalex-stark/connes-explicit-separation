module

public import Connes.Rim.Amplify

@[expose] public section
/-!
# Scaled estimates on the stacked action

No dimension comparison or scalar expansion is needed here.
All Hilbert–Schmidt quantities use the initial dimension d.
-/
namespace MIPStar.Connes.Rim

open ThomGame.Analysis Matrix
open Twins (Full liftAction amp amp_norm_le)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
variable {Q : Fin n → CMatrix d} {M e κ β : ℝ}

theorem transfer_ucp (R : Stack.Column U Q m) (hm : 0 < M)
    (hu : ∑ i, Q i ≤ M • (1:CMatrix d)) (hp : 0 ≤ e)
    (hb : ∑ i, matrixCoordinateEnergy U (Q i) ≤ (e/2)^2)
    (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (hc : FiniteUCPDefectControl U F.toLinearMap κ β)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧
      rectHSNorm d (X-Y) ≤ (Real.sqrt κ)⁻¹ *
        (Real.sqrt (matrixIntertwiningEnergy d R.v R.v X) + e) + M*β ∧
      Real.sqrt (matrixIntertwiningEnergy d R.v R.v Y) ≤ e + M*β := by
  let Z := amp n F.toLinearMap (embed R X)
  have hz : ‖Z‖ ≤ 1 := (amp_norm_le F hF _).trans (embed_contract R hx)
  obtain ⟨hd, he⟩ := lifted_estimate hm hu R hc X hx
  refine ⟨compress R Z,compress_contract R hz,?_,?_⟩
  · refine (compress_distance R X Z).trans (hd.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left (embed_root hp hb R hx)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) le_rfl
  · refine (compress_root hp hb R hz).trans ?_
    rw [add_comm e]
    exact add_le_add he le_rfl

end MIPStar.Connes.Rim
