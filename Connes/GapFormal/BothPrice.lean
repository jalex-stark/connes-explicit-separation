import Connes.GapFormal.JointPlay
import Connes.GapFormal.SpectralDeduction
import Connes.GapFormal.OppositeClaim

/-! Dinur/paper/costweighted.tex eq:bothprice and eq:finalbatch.
Combine the two deductions and specialize to the actual primary
and batch measurements. -/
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

open Fee
variable [DecidableEq ι]

variable {T U C V N E : Op ι}

open BridgeLift
namespace Joint
variable (j : Joint T U C V N E)

include j

/-- Prove the joint operator price retaining the primary variance credit (eq:bothprice). -/
theorem bothprice (hv : Vᴴ = V) (he : Eᴴ = E) :
    E ≤ (Fee.c+2) • T - Fee.r • U - credit • V := by
  refine form_le he ?_ fun v => ?_
  · simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,hv,
      j.tp.posSemidef.isHermitian.eq,j.up.posSemidef.isHermitian.eq]
  have e := to_forms j.advance v
  rw [add_mulVec,ip_add_r,sub_mulVec,smul_mulVec,ip_sub_r,ip_smul_r] at e
  rw [sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    ip_sub_r,ip_sub_r,ip_smul_r,ip_smul_r,ip_smul_r]
  linarith only [e,j.main_price v,j.opposite_price v]

end Joint

variable [Field F] (S H : Scan F ι) (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)

/-- Specialize the operator price to scalar and batch failures in the game (eq:bothprice). -/
theorem final_batch (k : Masks F) (h : k.Fits b) (p : Oppose S H) (q : ∀ t, S.free (Q t)) :
    D S (spent S) ≤ (2*qP) • ordinary S H + qJ • S.miss b Q -
      credit • variance (primary H) := by
  have j := joint_play S H b Q k h p q
  refine (j.bothprice (main_valid S H p).var_pos.posSemidef.isHermitian.eq
    (D_pos S _ (spent_pos S)).posSemidef.isHermitian.eq).trans_eq ?_
  unfold mixedLoss batchPart qP qJ
  module

#print axioms Joint.bothprice
#print axioms final_batch
end Channel
end MIPStar.GapFormal.ScalePrice
