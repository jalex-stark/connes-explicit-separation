import Connes.GapFormal.MainDefect

/-! Dinur/paper/costweighted.tex eq:bothprice. Apply the real
two-by-two certificate to the two pieces of Uξ. -/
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

/-- Express the conjugated reserve as a scalar form and a squared norm (eq:bothprice). -/
lemma reserve_form :
    ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) =
    (Fee.s*Fee.m)*ip (j.X *ᵥ v) (U *ᵥ j.X *ᵥ v) +
      K₀*N₂ (T *ᵥ j.X *ᵥ v - Fee.m • (U *ᵥ j.X *ᵥ v)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,ip_adj',conjTranspose_conjTranspose,
    reserve,add_mulVec,smul_mulVec,smul_mulVec,ip_add_r,ip_smul_r,ip_smul_r,
    form_sq j.budget_star,sub_mulVec,smul_mulVec]

/-- Pay for the auxiliary vector terms using the reserve and the discrepancy (eq:bothprice). -/
lemma reserve_plus :
    middle (T:=T) v (U *ᵥ j.X *ᵥ v) (U *ᵥ (v-j.X *ᵥ v)) (j.X *ᵥ v) (v-j.X *ᵥ v) ≤
      ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) - Fee.r*ip v (U *ᵥ v) +
      ℓ*N₂ ((T-U) *ᵥ v) := by
  have h := j.take_main (j.X *ᵥ v) (v-j.X *ᵥ v)
  rw [add_sub_cancel] at h
  have e : T *ᵥ v - U *ᵥ j.X *ᵥ v - U *ᵥ (v-j.X *ᵥ v) = (T-U) *ᵥ v := by
    rw [mulVec_sub,sub_mulVec]; abel
  rw [middle,e,j.reserve_form v]
  linarith only [h]

/-- Bound the ordinary failure price by the leading terms and retained squares (eq:bothprice). -/
lemma main_price :
    Fee.r*ip v (U *ᵥ v) ≤ j.leading v (Z C *ᵥ v) +
      ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) := by
  linarith only [j.lift v (U *ᵥ j.X *ᵥ v) (U *ᵥ (v-j.X *ᵥ v)),j.reserve_plus v]

#print axioms main_price
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
