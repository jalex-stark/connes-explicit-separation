import Connes.GapFormal.Across

/-! Dinur/paper/costdirect.tex eq:dualtest. Expand the stack and
separate the matching subspace. This proves the midpoint test directly. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Stack.Across
variable {A ι : Type} [Fintype A] [Fintype ι] {H K : Stack A ι}
  (h : H.Across K) (u v : ι → ℂ)
include h

/-- Reduce the cross term at one label to its matching joint effect (eq:dualtest). -/
lemma stack_cross (a : A) :
    ip ((H.E a*K.S) *ᵥ u) ((H.S*K.E a) *ᵥ v) = ip u ((H.E a*K.E a) *ᵥ v) := by
  rw [ip_adj,conjTranspose_mul,K.total.star,(H.orth a).star,mulVec_mulVec,
    Matrix.mul_assoc,← Matrix.mul_assoc (H.E a),H.one',← Matrix.mul_assoc,← h.lump,
    Matrix.mul_assoc,K.one]

/-- Expand the distance using the two live energies and the matching pairing (eq:dualtest). -/
theorem dist_eq : H.dist K u v =
    N₂ (live H K *ᵥ u)+N₂ (live H K *ᵥ v)-2*ip u (paired H K *ᵥ v) := by
  have hp (x : ι → ℂ) :
      ∑ a, N₂ ((H.E a*K.S) *ᵥ x) = N₂ (live H K *ᵥ x) := by
    simp only [live,← mulVec_mulVec,H.energy]
  have hq : ∑ a, N₂ ((H.S*K.E a) *ᵥ v) = N₂ (live H K *ᵥ v) := by
    simp only [← h.symm.lump,← mulVec_mulVec,K.energy]
    rw [mulVec_mulVec,← h.both]
    rfl
  simp only [dist,sq_sub,h.stack_cross,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,hp,hq,paired,sum_mulVec,ip_sum_r]

/-- Separate the distance on the matching block from both mismatch energies (eq:dualtest). -/
theorem blocks : H.dist K u v =
    N₂ (paired H K *ᵥ (u-v))+N₂ (miss H K *ᵥ u)+N₂ (miss H K *ᵥ v) := by
  rw [h.dist_eq,mulVec_sub,sq_sub,h.good.inner,h.mismatch.energy,h.mismatch.energy,
    h.alive.energy,h.alive.energy,h.good.energy,h.good.energy,miss,sub_mulVec,sub_mulVec,
    ip_sub_r,ip_sub_r]
  ring

/-- No commutation is assumed between two readouts on the same side (eq:dualtest). -/
theorem dualtest :
    2*N₂ (miss H K *ᵥ ((1/2:ℝ) • (u+v))) ≤ H.dist K u v := by
  rw [h.blocks,Matrix.mulVec_smul,mulVec_add,sq_scale,sq_plus]
  have e := sq_nonnegative (miss H K *ᵥ u - miss H K *ᵥ v)
  rw [sq_sub] at e
  linarith only [e,sq_nonnegative (paired H K *ᵥ (u-v))]

/-- At a single vector the distance is twice the mismatch energy (eq:dualtest). -/
theorem same : H.dist K u u = 2*N₂ (miss H K *ᵥ u) := by
  rw [h.blocks,sub_self,Matrix.mulVec_zero]
  simp [BridgeJoin.sq,two_mul]

end Stack.Across

#print axioms Stack.Across.blocks
#print axioms Stack.Across.dualtest
#print axioms Stack.Across.same
end MIPStar.GapFormal.ScalePrice
