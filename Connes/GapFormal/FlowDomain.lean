import Connes.GapFormal.FlowPinched

/-! costflow.tex. The trace-square sublevel set gives a compact
domain closed under all sufficiently small profitable insertions. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)


/-- Uniform trace bound for the optimization domain (sec:flow). -/
def radius (ι : Type) [Fintype ι] [DecidableEq ι] := 2*tr (1:Op ι)

/-- Positive operators whose squared norm is at most twice their trace (sec:flow). -/
def domain (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {T : Op ι | 0 ≤ T ∧ sqF T ≤ 2*tr T}

/-- The trace bound is nonnegative (sec:flow). -/
lemma radius_nn : 0 ≤ radius ι := mul_nonneg (by norm_num) (positive zero_le_one)

/-- The trace of every feasible operator is bounded by the radius (sec:flow). -/
lemma domain_bound (p : X ∈ domain ι) : tr X ≤ radius ι := by
  have h := HS.cs (1:Op ι) X
  have g : sqF (1:Op ι) = tr (1:Op ι) := by rw [sqF,dot,conjTranspose_one,Matrix.one_mul]
  rw [g,dot,conjTranspose_one,Matrix.one_mul] at h
  have f := mul_le_mul_of_nonneg_left p.2 (positive (zero_le_one : (0:Op ι) ≤ 1))
  by_contra! c
  exact (not_lt_of_ge (h.trans f)) (by
    rw [pow_two,mul_left_comm,← mul_assoc,← radius]
    exact mul_lt_mul_of_pos_right c (radius_nn.trans_lt c))

/-- The operator domain is compact (sec:flow). -/
lemma domain_compact : IsCompact (domain ι) := by
  letI : CStarAlgebra (Op ι) := {}
  have h : Continuous (sqF (ι := ι) (κ := ι)) := by
    unfold sqF dot
    apply cont_trace.comp
    fun_prop
  exact (compact_mass (ι := ι) (radius ι)).of_isClosed_subset
    (IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_le h (continuous_const.mul cont_trace)))
    (fun X p => ⟨p.1,domain_bound p⟩)

/-- Zero belongs to the operator domain (sec:flow). -/
lemma domain_zero : (0:Op ι) ∈ domain ι := ⟨le_rfl,by simp [sqF,dot,tr]⟩

/-- The domain contains every positive operator bounded by the affine slope (sec:flow). -/
lemma in_domain (a : 0 ≤ X) (h : X ≤ β • (1:Op ι)) : X ∈ domain ι := by
  have c := bound_left h a
  rw [Matrix.smul_mul,Matrix.one_mul,tr_smul] at c
  refine ⟨a,?_⟩
  rw [sqF,dot,a.posSemidef.isHermitian.eq]
  exact c.trans (mul_le_mul_of_nonneg_right (by norm_num [β]) (positive a))

#print axioms domain_compact
#print axioms in_domain
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
