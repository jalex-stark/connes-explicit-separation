import Connes.GapFormal.LiftChannel

/-! Dinur/paper/costprices.tex, local comparisons. Interpret
normalized agreement operators as the actual two-player events. -/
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
open MIPStar.Connes.Dinur.BridgeJoin
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable (P : Projectors A ι) (Q : Projectors B κ) [DecidableEq F]
  (f : A → F) (g : B → F)

/-- The product of the two local actions gives the tensor pairing (sec:prices). -/
lemma apart_pair (X : Op ι) (Y : Op κ) :
    ip v (((AL).op X * (BR).op Y) *ᵥ v) = pair v X Y := by
  change ip v (((X ⊗ₖ (1:Op κ))*((1:Op ι) ⊗ₖ Y)) *ᵥ v) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]; rfl

omit [Fintype F] in
/-- The complement of the matching mass is the mismatch event (sec:prices). -/
lemma wrong_measure :
    N₂ v - (∑ a, ∑ b, if f a = g b then pair v (P.E a) (Q.E b) else 0) =
    event v P Q (fun x y => decide (f x ≠ g y)) := by
  have e : ∑ a, ∑ b, pair v (P.E a) (Q.E b) = N₂ v := by
    simp only [← pair_sum_r,← pair_sum_l,P.sum,Q.sum,pair_one]
  rw [← e,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : f a = g b <;> simp [h]

/-- Express a mapped mismatch by comparison of coarse measurements (sec:prices). -/
lemma mismatch :
    N₂ v - (∑ c, pair v ((HS.coarse P f).E c) ((HS.coarse Q g).E c)) =
    event v P Q (fun x y => decide (f x ≠ g y)) := by
  exact congrArg (N₂ v - ·) (group_match v P.E Q.E f g) |>.trans (wrong_measure v P Q f g)

/-- Match the hashed comparison to the corresponding mismatch predicate (sec:prices). -/
lemma hashed_mismatch (k : FunctionSet F) (t : B → Seven) :
    N₂ v - (∑ c, pair v ((HS.coarse P f).E c) ((HS.coarse Q t).E (k c))) =
    event v P Q (fun x y => decide (k (f x) ≠ t y)) := by
  rw [← wrong_measure v P Q (fun x => k (f x)) t]
  apply congrArg (N₂ v - ·)
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,pair_sum_l]
  simp only [pair_sum_r]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (f a)]
  · by_cases e : k (f a) = t b <;> simp [e,eq_comm,pair]
  · intro c _ ne; simp [Ne.symm ne,pair]
  · simp

#print axioms mismatch
#print axioms hashed_mismatch
end Channel
end MIPStar.GapFormal.ScalePrice
