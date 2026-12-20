import Connes.GapFormal.HarmonicRetain

/-! costblock.tex. Retain the label when taking conditional variances. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- T_a, D₁ and R₁ at one point and one quadrature node (sec:flow). -/
def kept (u : ℝ) (i : F) := mix p.w (fun j => slice Q h (T j) i u)
/-- Sum of the variances of the individual label blocks (sec:flow). -/
def stackVar (u : ℝ) := ∑ i, varM p (fun j => slice Q h (T j) i u)
/-- Mismatch cost of the retained mean blocks (sec:flow). -/
def side (u : ℝ) := missed p T (kept Q h p T u)

/-- Each retained block mean is positive (sec:flow). -/
lemma kept_nn (u : ℝ) (i : F) : 0 ≤ kept Q h p T u i :=
  mix_nn p.pos _ fun j => slice_pos Q h (T j) i u

/-- The retained means sum to the full mean (sec:flow). -/
lemma kept_sum (u : ℝ) : ∑ i, kept Q h p T u i = barycenter Q h p T u := by
  simp only [kept,← m_sum,sum_slice,barycenter]

/-- The full mean dominates each retained block (sec:flow). -/
lemma kept_le (u : ℝ) (i : F) : kept Q h p T u i ≤ barycenter Q h p T u := by
  rw [← kept_sum]
  exact single_le_sum (f:=kept Q h p T u) (fun _ _ => kept_nn Q h p T u _) (mem_univ _)

/-- Compare the sum of label variances to the full variance (sec:flow). -/
lemma stack_eq (u : ℝ) : stackVar Q h p T u =
    scatter Q h p T u + (sqF (barycenter Q h p T u) - ∑ i, sqF (kept Q h p T u i)) := by
  have s (j : A) : ∑ i, sqF (slice Q h (T j) i u) = sqF (sample Q h (T j) u) := by
    simp only [slice_eq,resolve_r]
  simp only [stackVar,varM,sum_sub_distrib,← Draw.sum,s,scatter,barycenter,kept]
  abel

/-- Keeping labels can only increase the total variance (sec:flow). -/
theorem scatter_le (u : ℝ) : scatter Q h p T u ≤ stackVar Q h p T u := by
  rw [stack_eq]
  apply le_add_of_nonneg_right
  apply sub_nonneg.mpr
  refine (sum_le_sum (s:=univ) (g:=fun i => tr (kept Q h p T u i*barycenter Q h p T u))
    fun i _ => ?_).trans_eq ?_
  · rw [sqF,dot,(kept_nn Q h p T u i).posSemidef.isHermitian.eq]
    exact bound_right (kept_le Q h p T u i) (kept_nn Q h p T u i)
  · rw [← tr_sum,← Matrix.sum_mul,kept_sum,sq_trace (bary_nn Q h p T u),pow_two]

/-- Pay for both variance and local mismatch using the label variances and missed costs
(sec:flow). -/
theorem combined_cap (u : ℝ) :
    scatter Q h p T u + gapCost Q h p T u ≤ stackVar Q h p T u + 2*side Q h p T u := by
  rw [stack_eq,add_assoc]
  exact add_le_add le_rfl (mismatch_lb (bary_nn Q h p T u) p T _
    (kept_nn Q h p T u) (kept_le Q h p T u))

#print axioms scatter_le
#print axioms combined_cap
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
