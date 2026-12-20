import Connes.GapFormal.OriginalLeak
import Connes.GapFormal.PenaltyRange
import Connes.GapFormal.PricesJ

/-! Dinur/paper/costweighted.tex eq:jointM, matrix-order conclusion.
Here the difference T−mU is written as the scaled batch loss. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Field F] (S : Scan F ι) (u : ι → ℂ)
  (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Batch contribution to the combined failure effect (eq:jointM). -/
def batchPart := Fee.scale • S.miss b Q

/-- The scaled batch failure is positive (eq:jointM). -/
lemma batch_pos (g : ∀ t, S.free (Q t)) : 0 ≤ batchPart S b Q :=
  smul_nonneg Fee.sc_pos.le (miss_nn S b Q g)

/-- Evaluate the linear and quadratic batch terms on a vector (eq:jointM). -/
lemma value (g : ∀ t, S.free (Q t)) :
    ip u ((Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2) *ᵥ u) =
    (numerator*ip u (S.miss b Q *ᵥ u) - 4*N₂ (S.miss b Q *ᵥ u)) / Scan.denominator := by
  have h := (batch_pos S b Q g).posSemidef.isHermitian.eq
  rw [sub_mulVec,ip_sub_r,smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,form_sq h]
  rw [batchPart,smul_mulVec,ip_smul_r,sq_scale,Fee.s,Fee.K₀]
  have hd := Fee.den_pos
  have hs := Fee.sc_pos
  field_simp

/-- Compare the original leakage with the quadratic in the batch contribution (eq:jointM). -/
theorem joint_order (g : ∀ t, S.free (Q t)) (m : Masks F) (h : m.Fits b) :
    lossOp S ≤ Fee.s • batchPart S b Q - Fee.K₀ • batchPart S b Q ^ 2 := by
  have e := (batch_pos S b Q g).posSemidef.isHermitian.eq
  apply form_le (lossOp_pos S).posSemidef.isHermitian.eq
    (by rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_pow,
      star_trivial,star_trivial,e])
  intro v
  rw [lossOp_form,value S v b Q g,le_div_iff₀ Fee.den_pos,mul_comm]
  exact S.joint v b Q g m h

#print axioms joint_order
end Channel
end MIPStar.GapFormal.ScalePrice
