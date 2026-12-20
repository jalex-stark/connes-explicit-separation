import Connes.GapFormal.Frames

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace on the whole
bipartite vector. The two dual vectors absorb the positive shifted inverses. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q : Op ι} {t k c s : ℝ}

/-- Invert the strictly positive diagonal weights in the spectral frame (eq:ext). -/
lemma Frame.preimage (L : Frame P) (u : ι → ℂ) :
    ∃ a : ι → ℂ, L.U *ᵥ byCoord L.p a = u := by
  refine ⟨fun i => (L.p i)⁻¹ • (L.Uᴴ *ᵥ u) i,?_⟩
  have e : byCoord L.p (fun i => (L.p i)⁻¹ • (L.Uᴴ *ᵥ u) i) = L.Uᴴ *ᵥ u := by
    funext i
    exact smul_inv_smul₀ (L.bound i).1.ne' _
  rw [e,mulVec_mulVec,L.complete,one_mulVec]

/-- The frame's unitary change of basis preserves real inner products (eq:ext). -/
lemma Frame.ip (L : Frame P) (x y : ι → ℂ) :
    ip (L.U *ᵥ x) (L.U *ᵥ y) = ip x y := by
  rw [ip_adj,mulVec_mulVec,L.unit,one_mulVec]

/-- Simultaneous diagonal representation suffices for the transfer (eq:ext). -/
theorem Scalar.lift (h : Scalar t k c) (L : Frame P) (R : Frame Q) (e : R.U = L.U)
    (u v : ι → ℂ) :
    ∃ a b C, P *ᵥ a = u ∧ Q *ᵥ b = v ∧ Feasible P Q t k c u v a b C := by
  obtain ⟨a,ha⟩ := L.preimage u
  obtain ⟨b,hb⟩ := R.preimage v
  rw [e] at hb
  obtain ⟨C,hC⟩ := h.arrays L.p R.p L.bound R.bound a b
  have r := R.maps
  rw [e] at r
  refine ⟨L.U *ᵥ a,L.U *ᵥ b,L.U *ᵥ C,(L.maps a).trans ha,(r b).trans hb,?_⟩
  rw [← ha,← hb]
  simp only [Feasible,L.maps,r,← Matrix.mulVec_sub,← Matrix.mulVec_add,
    ← Matrix.mulVec_smul,L.ip,sq_unit L.unit]
  exact hC

/-- The shifted local means have a common basis, with no nondegeneracy assumption on either
unshifted mean (eq:ext). -/
theorem Scalar.product (h : Scalar t k c) {A : Op ι} {B : Op κ}
    (ha : 0 ≤ A) (hu : A ≤ 1) (hb : 0 ≤ B) (hv : B ≤ 1) (hs : 0 < s)
    (u v : ι × κ → ℂ) :
    let L := smooth s (A ⊗ₖ (1 : Op κ))
    let R := smooth s ((1 : Op ι) ⊗ₖ B)
    ∃ a b C, L *ᵥ a = u ∧ R *ᵥ b = v ∧ Feasible L R t k c u v a b C := by
  obtain ⟨P⟩ := frame ha hu hs
  obtain ⟨Q⟩ := frame hb hv hs
  dsimp only
  rw [smooth_left,smooth_right]
  exact h.lift (P.tensor Q.flat) (P.flat.tensor Q) rfl u v

#print axioms Scalar.lift
#print axioms Scalar.product
end MIPStar.GapFormal.Moving
