import Connes.GapFormal.MatrixSide
import Connes.GapFormal.PrefixPayment

/-! Dinur/paper/costcoherent.tex. Move the actual images and the joint
comparison into the two possible rectangular representations. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real ScalePrice ScalePrice.Stack
local notation "N₂" => BridgeJoin.sq
variable {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
  [DecidableEq ι] [DecidableEq κ] (P : Lens A ι) (Q : Lens B κ) (f : A → L) (g : B → L)


/-- A grouped readout commutes with its local image cut (sec:coherent). -/
lemma commute_cut (a) :
    (coarse P.toProjectors f).E a*P.cut=P.cut*(coarse P.toProjectors f).E a := by
  simp only [coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (P.commute i).symm
  · rw [Matrix.zero_mul,Matrix.mul_zero]

/-- The matching projection is the complement of the summary mismatch (sec:coherent). -/
lemma matched :
    1 - Stack.miss (readL P f) (readR Q g) =
      synchrony (coarse P.toProjectors f) (coarse Q.toProjectors g) := by
  rw [Stack.miss,Stack.full,sub_sub_cancel,Stack.paired,synchrony]
  refine sum_congr rfl fun a _ => ?_
  simp only [readL,readR,complete,onLeft,onRight,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,coarse]

/-- The left-oriented matrix mismatch equals the vector rejection energy (sec:coherent). -/
lemma matched_wrong (u : ι × κ → ℂ) :
    wrong (coarse P.toProjectors f) (flipped (coarse Q.toProjectors g)) (rect u) =
    N₂ (Stack.miss (readL P f) (readR Q g) *ᵥ u) := by
  rw [← aligned_loss,← apply_left,← rect_sub,rect_sq,← matched,
    Matrix.sub_mulVec,one_mulVec,sub_sub_cancel]

/-- The transposed mismatch gives the same rejection energy (sec:coherent). -/
lemma matched_wrong' (u : ι × κ → ℂ) :
    wrong (coarse Q.toProjectors g) (flipped (coarse P.toProjectors f)) (rect u)ᵀ =
    N₂ (Stack.miss (readL P f) (readR Q g) *ᵥ u) := by
  rw [← aligned_loss,← apply_right,← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq,
    ← matched,Matrix.sub_mulVec,one_mulVec,sub_sub_cancel]

variable {u v : ι × κ → ℂ}

/-- A vector supported on the right needs only the left cut after reshaping (sec:coherent). -/
theorem left_only (hv : ((1 : Op ι) ⊗ₖ Q.cut) *ᵥ v = v) :
    rect ((P.cut ⊗ₖ Q.cut) *ᵥ v) = P.cut*rect v := by
  have he : (P.cut ⊗ₖ (1 : Op κ)) *ᵥ v = (P.cut ⊗ₖ Q.cut) *ᵥ v := by
    conv_lhs => rhs; rw [← hv]
    rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [← he,rect_mul,transpose_one,Matrix.mul_one]

/-- A vector supported on the left needs only the right cut after transposition (sec:coherent). -/
theorem right_only (hu : (P.cut ⊗ₖ (1 : Op κ)) *ᵥ u = u) :
    (rect ((P.cut ⊗ₖ Q.cut) *ᵥ u))ᵀ = Q.cut*(rect u)ᵀ := by
  have he : ((1 : Op ι) ⊗ₖ Q.cut) *ᵥ u = (P.cut ⊗ₖ Q.cut) *ᵥ u := by
    conv_lhs => rhs; rw [← hu]
    rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [← he,rect_mul,Matrix.one_mul,Matrix.transpose_mul,transpose_transpose]

#print axioms matched_wrong
#print axioms matched_wrong'
#print axioms left_only
#print axioms right_only
end MIPStar.GapFormal.HS
