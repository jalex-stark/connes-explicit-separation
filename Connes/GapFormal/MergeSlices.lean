import Connes.GapFormal.MergeSecond

/-! Dinur/paper/costshort.tex eq:merged. Resolve the output of a
pinched operator into the original fine blocks. -/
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

/-- Matrix block of one outcome acting between two fine projections (eq:merged). -/
def slice (d : B) (x y : A) := P.E x *ᵥ M.E d *ᵥ P.E y *ᵥ u

/-- The diagonal slice is the corresponding pinched output block (eq:merged). -/
lemma at_self (d : B) (x : A) :
    slice P M u d x x = P.E x *ᵥ HS.pinch P (M.E d) *ᵥ u := by
  simp only [slice,mulVec_mulVec,HS.pinch_left,Matrix.mul_assoc]

/-- Sum over incoming labels to recover the whole outgoing block (eq:merged). -/
lemma at_all (d : B) (x : A) :
    ∑ y, slice P M u d x y = P.E x *ᵥ M.E d *ᵥ u := by
  simp only [slice,← mulVec_sum,← sum_mulVec,P.sum,one_mulVec]

/-- The selected collision sum gives one block of the coarsely pinched output (eq:merged). -/
lemma at_merge (k : FunctionSet A) (d : B) (x : A) :
    block (slice P M u d x) x k = P.E x *ᵥ HS.pinch (HS.coarse P k) (M.E d) *ᵥ u := by
  have e : P.E x * (HS.coarse P k).E (k x) = P.E x := by rw [HS.fine_coarse,if_pos rfl]
  have h : P.E x * HS.pinch (HS.coarse P k) (M.E d) =
      P.E x * M.E d * (HS.coarse P k).E (k x) := by
    calc
      _ = P.E x * ((HS.coarse P k).E (k x) * HS.pinch (HS.coarse P k) (M.E d)) := by
        rw [← Matrix.mul_assoc,e]
      _ = _ := by rw [HS.pinch_left,← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  rw [mulVec_mulVec,h]
  simp only [block,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,sum_mulVec]
  apply sum_congr rfl
  intro y _
  by_cases hy : k y = k x <;> simp [hit,hy,slice,mulVec_mulVec,Matrix.mul_assoc]

/-- All outcome slices together use at most the input energy (eq:merged). -/
lemma slice_cap :
    ∑ d, ∑ x, ∑ y, N₂ (slice P M u d x y) ≤ N₂ u := by
  have e (d : B) : ∑ x, ∑ y, N₂ (slice P M u d x y) =
      ∑ y, N₂ (M.E d *ᵥ P.E y *ᵥ u) := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => resolve P _
  simp only [e]
  rw [sum_comm]
  exact (sum_le_sum fun y _ => povm_cap M (P.E y *ᵥ u)).trans_eq (resolve P u)

#print axioms at_merge
#print axioms slice_cap
end Leakage
end MIPStar.GapFormal.ScalePrice
