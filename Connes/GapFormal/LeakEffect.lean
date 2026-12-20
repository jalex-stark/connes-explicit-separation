import Connes.GapFormal.MatrixMean

/-! Dinur/paper/costbatch.tex eq:credit. Express the one-sided
operator M in terms of fine readouts before hashing. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 220000
set_option maxRecDepth 512

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (P : Projectors A ι) (N : POVM B ι)

/-- Leakage effect formed from the squares of the pinched readouts (eq:credit). -/
def errorOp := 1 - ∑ c, (HS.pinch P (N.E c))^2

/-- The leakage effect is Hermitian (eq:credit). -/
lemma err_herm : (errorOp P N)ᴴ = errorOp P N := by
  have h (c : B) := (N.posSemidef c).isHermitian.eq
  simp only [errorOp,conjTranspose_sub,conjTranspose_one,conjTranspose_sum,conjTranspose_pow,
    HS.pinch_star,h]

/-- Its quadratic form equals the vector leakage (eq:credit). -/
lemma err_form (u : ι → ℂ) : ip u (errorOp P N *ᵥ u) = leak P N u := by
  have h (c : B) := (HS.pinch_pos P (N.posSemidef c).nonneg).posSemidef.isHermitian.eq
  simp only [errorOp,sub_mulVec,one_mulVec,ip_sub_r,sum_mulVec,ip_sum_r,ip_self,leak]
  congr 1
  exact sum_congr rfl fun c _ => form_sq (R:=HS.pinch P (N.E c)) (h c) u

/-- The leakage effect is positive (eq:credit). -/
lemma err_pos : 0 ≤ errorOp P N :=
  from_forms (err_herm P N) fun u => (leak_nn P N u).trans_eq (err_form P N u).symm

/-- The leakage effect is bounded above by the identity (eq:credit). -/
lemma err_le : errorOp P N ≤ 1 := by
  unfold errorOp
  apply sub_le_self
  refine sum_nonneg fun c _ => ?_
  apply Channel.sq_pos (R:=HS.pinch P (N.E c))
  rw [HS.pinch_star,(N.posSemidef c).isHermitian.eq]

#print axioms err_form
#print axioms err_pos
#print axioms err_le
end Channel
end MIPStar.GapFormal.ScalePrice
