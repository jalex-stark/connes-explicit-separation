import Connes.GapFormal.MatrixMean

/-! Dinur/paper/costweighted.tex eq:bothC. Instead of sampling
balanced signs, use their covariance projection on the seven-bit space. -/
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

variable (v : F → ι → ℂ) (k : FunctionSet F) (u : ι → ℂ)

/-- Compute the sum of squares after subtracting the mean (eq:bothC). -/
lemma center_cost (x : Seven → ι → ℂ) :
    ∑ d, N₂ (x d - chi • ∑ e, x e) = (∑ d, N₂ (x d)) - chi*N₂ (∑ d, x d) := by
  simp only [sq_sub,sq_scale,ip_smul_r,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← ip_sum_left,ip_self]
  norm_num only [chi]
  ring

omit [Fintype ι] in
/-- Grouping by hash output preserves the sum (eq:bothC). -/
lemma gather_all : ∑ d, gather k v d = ∑ a, v a := by
  unfold gather
  rw [sum_comm]
  simp

/-- Test the centered groups against a family of zero sum (eq:bothC). -/
lemma cross_gather (x : Seven → ι → ℂ) (h : ∑ d, x d = 0) :
    ∑ d, ip (gather k v d - chi • ∑ a, v a) (x d) =
    ∑ a, ip (v a) (x (k a)) := by
  simp only [ip_sub_l,sum_sub_distrib,← ip_sum_r,h,iz,sub_zero]
  simp only [gather,ip_sum_left]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (k i)]
  · rw [if_pos rfl]
  · intro j _ hj; rw [if_neg (Ne.symm hj),zi]
  · simp

variable [DecidableEq ι] (V : Projectors Seven ι)
/-- Subtract the uniform share of the identity from a projector (eq:bothC). -/
def centered (d : Seven) := V.E d - chi • (1 : Op ι)

/-- Apply a centered outcome operator to a vector (eq:bothC). -/
lemma ctr_apply (d : Seven) :
    centered V d *ᵥ u = V.E d *ᵥ u - chi • u := by
  rw [centered,sub_mulVec,smul_mulVec,one_mulVec]

/-- Centered outcomes sum to zero on each vector (eq:bothC). -/
lemma ctr_zero : ∑ d, centered V d *ᵥ u = 0 := by
  simp only [ctr_apply,sum_sub_distrib,← sum_mulVec,V.sum,one_mulVec,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num [chi]

/-- The centered projective outcomes retain a fixed fraction of the squared norm (eq:bothC). -/
lemma ctr_cost : ∑ d, N₂ (centered V d *ᵥ u) = (1-chi)*N₂ u := by
  have h := center_cost (fun d => V.E d *ᵥ u)
  rw [← sum_mulVec,V.sum,one_mulVec,Leakage.resolve] at h
  simp only [ctr_apply,h,sub_mul,one_mul]

#print axioms center_cost
#print axioms cross_gather
#print axioms ctr_cost
end Channel
end MIPStar.GapFormal.ScalePrice
