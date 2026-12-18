module

public import Connes.Restack.Bridge
public import Connes.Restack.Normalize
public import Connes.CrownReady

@[expose] public section
/-! FINITE2 §5, full two-sign transfer of (16). The channel is applied
simultaneously to every block, then compressed with the adjoint column.
Trace preservation is unnecessary for this stage of the transfer. -/

namespace MIPStar.Connes.Restack

open ThomGame.Analysis Matrix Refine
open Twins (amp amp_norm_le liftAction)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
  {C : OverlapCover U n}

set_option exponentiation.threshold 1024

private theorem gap_coefficient : (Real.sqrt ((1 / 2 : ℝ)^20))⁻¹ = 1024 := by
  rw [show (1 / 2 : ℝ)^20 = ((1 / 2 : ℝ)^10)^2 by norm_num, Real.sqrt_sq (by positivity)]
  norm_num

/-- The original UCP bound at tolerance 2⁻²²² already suffices once a
pruned family is available. -/
theorem transfer_ucp (R : Pruned C m) (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    {β : ℝ} (hβ : β ≤ (1 / 2 : ℝ)^222)
    (hc : FiniteUCPDefectControl U F.toLinearMap ((1 / 2 : ℝ)^20) β) :
    ScaledSmooth d R.W := by
  intro X hx
  let Z := amp n F.toLinearMap (embed R X)
  have hz : ‖Z‖ ≤ 1 := (amp_norm_le F hF _).trans (embed_contract R hx)
  have hb : ((1 / 2 : ℝ)^59)⁻¹ * β ≤ (1 / 2 : ℝ)^163 :=
    (mul_le_mul_of_nonneg_left hβ (by positivity)).trans (by norm_num)
  obtain ⟨hd, he⟩ := lifted_estimate R hc X hx
  rw [gap_coefficient] at hd
  change rectHSNorm d (embed R X - Z) ≤ 1024 *
    Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) (embed R X)) +
      ((1 / 2 : ℝ)^59)⁻¹ * β at hd
  change Real.sqrt (matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) Z) ≤
    ((1 / 2 : ℝ)^59)⁻¹ * β at he
  refine ⟨compress R Z, compress_contract R hz, ?_, ?_⟩
  · refine (compress_distance R X Z).trans ?_
    linarith only [hd, embed_root R hx, hb]
  · refine (compress_root R hz).trans ?_
    linarith only [he, hb]

#print axioms transfer_ucp

end MIPStar.Connes.Restack
