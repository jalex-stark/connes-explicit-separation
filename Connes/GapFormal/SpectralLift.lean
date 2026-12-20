import Connes.GapFormal.PriceCoords

/-! Dinur/paper/costweighted.tex eq:bothprice. The tested inequality
applied in the common T basis, without diagonalizing U or C there. -/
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

open Components

/-- Terms involving the two auxiliary vectors in the spectral test (eq:bothprice). -/
def middle (x δ : ι → ℂ) :=
  A₀*N₂ a + 2*b₀*ip a b + d₀*N₂ b - 2*(Fee.r+b₀)*ip a δ - (Fee.r+d₀)*ip b δ +
    K₀*N₂ (T *ᵥ x-Fee.m • a) + ℓ*N₂ (T *ᵥ v-a-b)

/-- Terms involving the input and scaled variance in the spectral test (eq:bothprice). -/
def leading (z : ι → ℂ) :=
  ip v (j.G *ᵥ v) - 2*ip v ((1-T) *ᵥ j.P *ᵥ z) - ip z (j.P *ᵥ z) +
    rateZ*ip z (j.capOp *ᵥ z)

/-- Compute each coordinate of the weighted shifted operator (eq:bothprice). -/
lemma on_X (k : ι × Bool) :
    read j.tp (j.X *ᵥ v) k =
    eigenX (eig j.tp k.1) (read j.tp v k) (read j.tp (Z C *ᵥ v) k) := by
  rw [X,W,← mulVec_mulVec,apply_diag,add_mulVec,sub_mulVec,one_mulVec,
    plus,minus,apply_T,eigenX,mulX,Function.comp_apply]
  ring

/-- Sum the scalar inequality over both real components in the common basis (eq:bothprice). -/
theorem lift :
    0 ≤ j.leading v (Z C *ᵥ v) + middle (T:=T) v a b (j.X *ᵥ v) (v-j.X *ᵥ v) := by
  let z := Z C *ᵥ v
  have h : 0 ≤ ∑ k, Fee.test (eig j.tp k.1) (read j.tp v k) (read j.tp z k)
      (read j.tp a k) (read j.tp b k) :=
    sum_nonneg fun k _ => test_nn _ _ _ _ _ (j.interval k.1)
  refine h.trans_eq ?_
  unfold leading middle
  simp only [Components.inner j.tp,Components.square j.tp,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Fee.test,G,P,capOp,sub_mulVec,one_mulVec,minus,apply_T,Components.scalar,
    apply_diag,Function.comp_apply,on_X,z]
  ring

#print axioms on_X
#print axioms lift
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
