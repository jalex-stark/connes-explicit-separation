import scratch.connes.Twins.Bridge
import scratch.connes.Twins.Normalize
import scratch.connes.CrownReady

/-! FINITE2 §5, full two-sign transfer of (16). The channel is applied
simultaneously to every block, then compressed with the adjoint column.
Trace preservation is unnecessary for this stage of the transfer. -/

namespace MIPStar.Connes.Twins

open AltPort Matrix Stack Cover
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
  {C : OverlapCover U n}

set_option exponentiation.threshold 1024

private theorem gap_coefficient : (Real.sqrt ((1 / 2 : ℝ)^20))⁻¹ = 1024 := by
  rw [show (1 / 2 : ℝ)^20 = ((1 / 2 : ℝ)^10)^2 by norm_num, Real.sqrt_sq (by positivity)]
  norm_num

/-- The original UCP bound at tolerance 2⁻⁴⁵⁸ already suffices once a
pruned family is available. -/
theorem transfer_ucp (R : Pruned C m) (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    {β : ℝ} (hβ : β ≤ (1 / 2 : ℝ)^458)
    (hc : FiniteUCPDefectControl U F.toLinearMap ((1 / 2 : ℝ)^20) β) :
    Smooth d R.W := by
  intro X hx
  let Z := amp n F.toLinearMap (embed R X)
  have hz : ‖Z‖ ≤ 1 := (amp_norm_le F hF _).trans (embed_contract R hx)
  have hb : ((1 / 2 : ℝ)^140)⁻¹ * β ≤ (1 / 2 : ℝ)^318 :=
    (mul_le_mul_of_nonneg_left hβ (by positivity)).trans (by norm_num)
  obtain ⟨hd, he⟩ := lifted_estimate R hc X hx
  rw [gap_coefficient] at hd
  change rectHSNorm d (embed R X - Z) ≤ 1024 *
    Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) (embed R X)) +
      ((1 / 2 : ℝ)^140)⁻¹ * β at hd
  change Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) Z) ≤
    ((1 / 2 : ℝ)^140)⁻¹ * β at he
  refine ⟨compress R Z, compress_contract R hz, ?_, ?_⟩
  · refine (compress_distance R X Z).trans ?_
    linarith only [hd, embed_root R hx, hb]
  · refine (compress_root R hz).trans ?_
    linarith only [he, hb]

/-- Condition (16) with the denominator of the original matrices. -/
theorem transfer (R : Pruned C m) (hready : Crown.Ready U ((1 / 2 : ℝ)^4550)) :
    Smooth d R.W := by
  obtain ⟨F, hF, _, hc⟩ := hready
  exact transfer_ucp R F hF
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)) hc

/-- Condition (16) with the intrinsic denominator of the enlarged space. -/
theorem transfer_normal (R : Pruned C m) (hready : Crown.Ready U ((1 / 2 : ℝ)^4550)) :
    NormalSmooth R.W :=
  normalize_pruned R (transfer R hready)

#print axioms transfer_ucp
#print axioms transfer
#print axioms transfer_normal

end MIPStar.Connes.Twins
