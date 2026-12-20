import Connes.GapFormal.SpectralLift

/-! Dinur/paper/costweighted.tex. Use U ≥ U² against the entire
two-by-two matrix of coefficients, including the negative cross term. -/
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

variable (x y : ι → ℂ)

omit [DecidableEq ι] in
/-- Evaluate the positive two by two form using a positive operator (sec:weighted). -/
lemma paired {D : Op ι} (h : 0 ≤ D) :
    0 ≤ A₀*ip x (D *ᵥ x) + 2*b₀*ip x (D *ᵥ y) + d₀*ip y (D *ᵥ y) := by
  have e (u : ι → ℂ) : 0 ≤ ip u (D *ᵥ u) :=
    (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg u)).1
  obtain ⟨ha,_,hd⟩ := ab_ok
  have hc : ip y (D *ᵥ x) = ip x (D *ᵥ y) := by
    rw [ip_sym,ip_adj,h.posSemidef.isHermitian.eq]
  have g := e (A₀ • x + b₀ • y)
  simp only [mulVec_add,Matrix.mulVec_smul,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,hc] at g
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [g,mul_nonneg (sub_nonneg.mpr hd.le) (e y)]

include j in
/-- Apply the paired estimate to the difference between a contraction and its square
(sec:weighted). -/
lemma defect :
    0 ≤ A₀*(ip x (U *ᵥ x)-N₂ (U *ᵥ x)) +
      2*b₀*(ip (U *ᵥ x) y-ip (U *ᵥ x) (U *ᵥ y)) +
      d₀*(ip y (U *ᵥ y)-N₂ (U *ᵥ y)) := by
  have e := paired x y (sub_nonneg.mpr (sq_contr j.up j.uu))
  have k := j.up.posSemidef.isHermitian.eq
  simp only [sub_mulVec,ip_sub_r,form_sq k] at e
  rw [ip_adj,ip_adj,k,mulVec_mulVec,← pow_two]
  exact e

include j in
/-- Extract the price of the ordinary failure from the paired inequality (sec:weighted). -/
lemma take_main :
    A₀*N₂ (U *ᵥ x) + 2*b₀*ip (U *ᵥ x) (U *ᵥ y) + d₀*N₂ (U *ᵥ y) -
      2*(Fee.r+b₀)*ip (U *ᵥ x) y - (Fee.r+d₀)*ip (U *ᵥ y) y ≤
    (Fee.s*Fee.m)*ip x (U *ᵥ x) - Fee.r*ip (x+y) (U *ᵥ (x+y)) := by
  have h := j.defect x y
  have k := j.up.posSemidef.isHermitian.eq
  have he : ip y (U *ᵥ x) = ip (U *ᵥ x) y := ip_sym ..
  have hf : ip x (U *ᵥ y) = ip (U *ᵥ x) y := by rw [ip_adj,k]
  rw [mulVec_add,ip_add_l,ip_add_r,ip_add_r,he,hf,ip_sym (U *ᵥ y) y]
  unfold A₀ at *
  linarith only [h]

#print axioms paired
#print axioms take_main
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
