import Connes.GapFormal.SpectralLift

/-! Dinur/paper/costweighted.tex eq:bothC and eq:bothprice. One
part of C pays the primary variance and discrepancy, the rest pays
the scalar inverse along Zξ. -/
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

variable (v a b : ι → ℂ)

include j in
/-- Use mixed variance for the primary credit and squared discrepancy (eq:bothC). -/
lemma primary_credit :
    credit*ip v (V *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) ≤ g*ip v (C *ᵥ v) := by
  have e := mul_le_mul_of_nonneg_left (to_forms j.lower v) (show 0 ≤ g by norm_num [g])
  have h : (T-U)ᴴ = T-U := by
    rw [conjTranspose_sub,j.tp.posSemidef.isHermitian.eq,j.up.posSemidef.isHermitian.eq]
  rw [add_mulVec,smul_mulVec,smul_mulVec,ip_add_r,ip_smul_r,ip_smul_r,form_sq h] at e
  refine le_trans (le_of_eq ?_) e
  rw [credit,ℓ]; ring

/-- Use the remaining fraction of variance for the inverse edge term (eq:bothC). -/
lemma edge_credit :
    rateZ*ip (Z C *ᵥ v) (j.capOp *ᵥ Z C *ᵥ v) ≤ (η-g)*ip v (C *ᵥ v) := by
  have e := to_forms j.pay_cap v
  rw [smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,← mulVec_mulVec,← mulVec_mulVec] at e
  rw [ip_adj,j.Z_star]
  exact e

/-- Evaluate the initial operator on a vector (eq:bothC). -/
lemma initial_form :
    ip v (j.initial *ᵥ v) =
      ip v (j.G *ᵥ v) + η*ip v (C *ᵥ v) -
      2*ip v ((1-T) *ᵥ j.P *ᵥ Z C *ᵥ v) - ip (Z C *ᵥ v) (j.P *ᵥ Z C *ᵥ v) := by
  have e : ip v (Z C *ᵥ j.P *ᵥ (1-T) *ᵥ v) =
      ip v ((1-T) *ᵥ j.P *ᵥ Z C *ᵥ v) := by
    rw [ip_sym,ip_adj,j.Z_star,ip_adj,j.P_star,ip_adj,j.ys]
  simp only [initial,sub_mulVec,add_mulVec,smul_mulVec,← mulVec_mulVec,
    ip_sub_r,ip_add_r,ip_smul_r] at e ⊢
  rw [e,ip_adj,j.Z_star]
  ring

/-- The initial operator covers the leading terms, primary credit and discrepancy (eq:bothC). -/
lemma opposite_price :
    j.leading v (Z C *ᵥ v) + credit*ip v (V *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) ≤
    ip v (j.initial *ᵥ v) := by
  rw [j.initial_form,leading]
  linarith only [j.primary_credit v,j.edge_credit v]

#print axioms opposite_price
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
