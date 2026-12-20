import Connes.GapFormal.MergeLeak

/-! Dinur/paper/costbatch.tex eq:credit and costreuse.tex. Split off the
correct first block. Charge the seven-bit cap only to the wrong block. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (P : Projectors A ι) (M : POVM B ι) (u : ι → ℂ)

/-- A pinched operator commutes with every fine projection (eq:credit). -/
lemma pass (x : A) (R : Op ι) :
    HS.pinch P R *ᵥ P.E x *ᵥ u = P.E x *ᵥ HS.pinch P R *ᵥ u := by
  rw [mulVec_mulVec,mulVec_mulVec,HS.pinch_left,HS.pinch_right]

/-- Separate the leakage of one projected component from its complement (eq:credit). -/
lemma split (x : A) :
    leak P M u = leak P M (P.E x *ᵥ u) + leak P M (u-P.E x *ᵥ u) := by
  have h := HS.orth P x
  simp only [leak,mulVec_sub,pass,h.complement,sum_sub_distrib]
  ring

/-- Resolve total leakage as the sum over the original fine blocks (eq:credit). -/
lemma split_all : ∑ x, leak P M (P.E x *ᵥ u) = leak P M u := by
  simp only [leak,pass,sum_sub_distrib,resolve]
  rw [sum_comm]
  simp only [resolve]

/-- Pay for leakage in the selected block using its designated outcome (eq:credit). -/
lemma correct (x : A) (c : B) :
    leak P M (P.E x *ᵥ u) ≤
    2*ip (P.E x *ᵥ u) (P.E x *ᵥ u - M.E c *ᵥ P.E x *ᵥ u) := by
  let v := P.E x *ᵥ u
  have hv : P.E x *ᵥ v = v := (HS.orth P x).applied u
  have h : ip v (HS.pinch P (M.E c) *ᵥ v) = ip v (M.E c *ᵥ v) := by
    have e : HS.pinch P (M.E c) *ᵥ v = P.E x *ᵥ M.E c *ᵥ v := by
      change HS.pinch P _ *ᵥ P.E x *ᵥ u = P.E x *ᵥ M.E c *ᵥ P.E x *ᵥ u
      rw [mulVec_mulVec,HS.pinch_right,mulVec_mulVec,mulVec_mulVec]
    rw [e,(HS.orth P x).reduce _ _ hv]
  have hl := sq_nonnegative (v - HS.pinch P (M.E c) *ᵥ v)
  rw [sq_sub,h] at hl
  have he := single_le_sum (f:=fun d => N₂ (HS.pinch P (M.E d) *ᵥ v))
    (fun d _ => sq_nonnegative _) (mem_univ c)
  change leak P M v ≤ 2*ip v (v-M.E c *ᵥ v)
  rw [leak,ip_sub_r,ip_self]
  linarith only [hl,he]

/-- Separate the selected block's error from the seven-bit cap on the other blocks (eq:credit). -/
theorem charge (N : POVM Seven ι) (x : A) (c : Seven) (eq : Prop) [Decidable eq] :
    (if eq then 0 else leak P N u) ≤
    (if eq then 0 else (1-chi)*N₂ (u-P.E x *ᵥ u)) +
    2*ip (P.E x *ᵥ u) (P.E x *ᵥ u - N.E c *ᵥ P.E x *ᵥ u) := by
  by_cases h : eq
  · rw [if_pos h,if_pos h,zero_add]
    exact (leak_nn P N _).trans (correct P N u x c)
  rw [if_neg h,if_neg h,split P N u x,add_comm]
  exact add_le_add (leak_cap P _ N) (correct P N u x c)

#print axioms split_all
#print axioms charge
end Leakage
end MIPStar.GapFormal.ScalePrice
