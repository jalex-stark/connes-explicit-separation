import Connes.GapFormal.InspectionFees

/-! Dinur/paper/costdirect.tex eq:separate, applied in the joint
space. Split the actual displacement costs into matching and losing
blocks before using the entropy price. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R J : Op ι}
  {z u v : ι → ℂ} {r : ℝ}

/-- A projection commuting with a cut also commutes with its complement (eq:separate). -/
lemma complement_comm (h : P*J = J*P) : P*(1-J) = (1-J)*P := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,h]

omit [DecidableEq ι] in
/-- A cut commutes with the product of two operators commuting with it (eq:separate). -/
lemma joint_comm (h : P*J = J*P) (g : Q*J = J*Q) : P*Q*J = J*(P*Q) := by
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Estimate the projected endpoint with a weighted correction on the overlap (eq:separate). -/
private lemma projected (h : Orth R) (e : Orth J) (he : R*J = J*R)
    (hz : R *ᵥ z = z) (hr : 0 < r) (u : ι → ℂ) :
    N₂ (J *ᵥ u) ≤ (1+1/r)*N₂ (J *ᵥ z)+N₂ (J *ᵥ (z-u))+r*N₂ (R *ᵥ (J *ᵥ (z-u))) := by
  have hf : R *ᵥ (J *ᵥ z) = J *ᵥ z := by rw [mulVec_mulVec,he,← mulVec_mulVec,hz]
  have a := projected_event h e he hf (t:=r+1) (by linarith) (J *ᵥ u)
  rw [e.applied,e.applied,Moving.weight,add_sub_cancel_right,← mulVec_sub] at a
  linarith only [a]

/-- Separate the matched residual into two local errors and the overlap term (eq:separate). -/
private lemma matched (h : Orth P) (g : Orth Q) (hc : P*Q = Q*P)
    (he : P*J = J*P) (hf : Q*J = J*Q)
    (hu : P *ᵥ (z-u) = z-u) (hv : Q *ᵥ (z-v) = z-v) :
    N₂ ((1-J) *ᵥ (u-v)) ≤
      N₂ ((1-J) *ᵥ (z-u))+N₂ ((1-J) *ᵥ (z-v))+
      N₂ ((P*Q) *ᵥ ((1-J) *ᵥ (z-u))) + N₂ ((P*Q) *ᵥ ((1-J) *ᵥ (z-v))) := by
  let a := (1-J) *ᵥ (z-u)
  let b := (1-J) *ᵥ (z-v)
  have pa : P *ᵥ a = a := by
    unfold a
    rw [mulVec_mulVec,complement_comm he,← mulVec_mulVec,hu]
  have qb : Q *ᵥ b = b := by
    unfold b
    rw [mulVec_mulVec,complement_comm hf,← mulVec_mulVec,hv]
  have hh := sq_nonnegative ((P*Q) *ᵥ a+(P*Q) *ᵥ b)
  rw [sq_plus,h.cross g a b hc pa qb] at hh
  rw [show (1-J) *ᵥ (u-v) = b-a by
    unfold a b
    rw [← mulVec_sub,sub_sub_sub_cancel_left],sq_sub,ip_sym b a]
  change N₂ b+N₂ a-2*ip a b ≤ N₂ a+N₂ b+N₂ ((P*Q) *ᵥ a)+N₂ ((P*Q) *ᵥ b)
  linarith only [hh]

/-- Sum the complementary projection costs using the larger of the two weights (eq:separate). -/
private lemma split_charge (e : Orth J) (he : R*J = J*R)
    (u : ι → ℂ) (r : ℝ) :
    N₂ ((1-J) *ᵥ u)+N₂ (J *ᵥ u)+N₂ (R *ᵥ ((1-J) *ᵥ u))+r*N₂ (R *ᵥ (J *ᵥ u)) ≤
    N₂ u+max 1 r*N₂ (R *ᵥ u) := by
  rw [mulVec_mulVec,complement_comm he,← mulVec_mulVec,
    sub_mulVec,one_mulVec,e.complement]
  have ht := mul_le_mul_of_nonneg_right (le_max_left 1 r)
    (sq_nonnegative ((1-J) *ᵥ (R *ᵥ u)))
  have hu := mul_le_mul_of_nonneg_right (le_max_right 1 r)
    (sq_nonnegative (J *ᵥ (R *ᵥ u)))
  rw [sub_mulVec,one_mulVec,e.complement] at ht
  rw [sub_mulVec,one_mulVec,e.complement,show R *ᵥ (J *ᵥ u) = J *ᵥ (R *ᵥ u) by
    rw [mulVec_mulVec,he,← mulVec_mulVec]]
  linarith only [ht,hu]

/-- Matching plus two losing blocks. Nothing about the correlation of the two prompts is required
in this inequality (eq:separate). -/
theorem separate_blocks (h : Orth P) (g : Orth Q) (hc : P*Q = Q*P)
    (e : Orth J) (he : P*J = J*P) (hf : Q*J = J*Q)
    (hz : (P*Q) *ᵥ z = z) (hu : P *ᵥ u = u) (hv : Q *ᵥ v = v) (hr : 0 < r) :
    N₂ ((1-J) *ᵥ (u-v)) + N₂ (J *ᵥ u) + N₂ (J *ᵥ v) ≤
    2*(1+1/r)*N₂ (J *ᵥ z)+(N₂ (z-u)+N₂ (z-v))+
      max 1 r*(N₂ ((P*Q) *ᵥ (z-u))+N₂ ((P*Q) *ᵥ (z-v))) := by
  have hp : P *ᵥ z = z := by rw [← hz,← mulVec_mulVec,h.applied]
  have hq : Q *ᵥ z = z := by rw [← hz,hc,← mulVec_mulVec,g.applied]
  have ha : P *ᵥ (z-u) = z-u := by rw [mulVec_sub,hp,hu]
  have hb : Q *ᵥ (z-v) = z-v := by rw [mulVec_sub,hq,hv]
  have j := joint_comm he hf
  linarith only [matched h g hc he hf ha hb,projected (h.joint g hc) e j hz hr u,
    projected (h.joint g hc) e j hz hr v,split_charge e j (z-u) r,split_charge e j (z-v) r]

#print axioms separate_blocks
end MIPStar.GapFormal.ScalePrice
