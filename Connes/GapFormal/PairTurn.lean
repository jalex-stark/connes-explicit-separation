import Connes.GapFormal.LocalCompression

/-! Dinur/paper/costgrove.tex. Tensor symmetry and the cubic
orientation comparison applied to the two dual operators. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reverse the vector to exchange the order in a tensor pairing (sec:grove). -/
lemma flip_pair (X : Op ι) (Y : Op κ) :
    pair (reverse v) Y X = pair v X Y := by
  unfold pair
  apply congrArg Complex.re
  unfold dotProduct
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a => ?_
  simp only [Equiv.prodComm_apply,Pi.star_apply,reverse,Matrix.mulVec,dotProduct]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun b => ?_
  simp only [Equiv.prodComm_apply,kroneckerMap_apply,mul_comm]
  rw [mul_comm (v b.swap)]; rfl

omit [DecidableEq ι] in
/-- Evaluate a positive operator on an arbitrary vector (sec:grove). -/
lemma ip_pos {X : Op ι} (h : 0 ≤ X) (w : ι → ℂ) : 0 ≤ ip w (X *ᵥ w) :=
  (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg w)).1

/-- Control the mixed cubic moment by two neighboring moments (sec:grove). -/
lemma cubic {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    pair v (X^2) Y + pair v (X^2) Y ≤ pair v (X^2*X) 1 + pair v X (Y^2) := by
  let l := (AL).op X
  let r := (BR).op Y
  have he : (l-r)ᴴ = l-r := by
    rw [conjTranspose_sub,((AL).positive h).posSemidef.isHermitian.eq,
      ((BR).positive k).posSemidef.isHermitian.eq]
  have d := ip_pos (self_nn ((AL).positive h) he) v
  have a : (l-r)*l*(l-r) = (AL).op (X^2*X)*(BR).op 1 -
      (AL).op (X^2)*(BR).op Y - (AL).op (X^2)*(BR).op Y +
      (AL).op X*(BR).op (Y^2) := by
    have c : r*l = l*r := (Actor.apart X Y).eq.symm
    rw [map_mul,map_pow,map_pow,map_one,Matrix.mul_one,pow_two,pow_two,
      Matrix.sub_mul,c,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc l r l,c]
    simp only [Matrix.mul_assoc,l,r]
    abel
  rw [a,add_mulVec,sub_mulVec,sub_mulVec,ip_add_r,ip_sub_r,ip_sub_r,
    apart_pair,apart_pair,apart_pair] at d
  linarith only [d]

#print axioms flip_pair
#print axioms cubic
end Grove
end MIPStar.GapFormal.ScalePrice
