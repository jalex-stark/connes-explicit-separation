import Connes.GapFormal.FlowAction

/-! costflow.tex eq:variational. A compact positive trace ball with
zero allowed, including in dimension zero. -/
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

open BridgeLift Unitary

variable {H : Op ι} (a : 0 ≤ H)

/-- The trace of a spectral multiplier is the sum of its coefficients (eq:variational). -/
lemma tr_act (f : ι → ℝ) : tr (act a f) = ∑ i, f i := by
  change tr (conjStarAlgAut ℂ _ a.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ f))) = _
  rw [conjStarAlgAut_apply,cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [tr]

include a in
/-- The trace of a positive matrix is the sum of its eigenvalues (eq:variational). -/
lemma tr_eig : tr H = ∑ i, eig a i := by
  simpa only [act_eig] using tr_act a (eig a)

include a in
/-- A positive matrix is bounded by its trace times the identity (eq:variational). -/
lemma le_mass : H ≤ tr H • (1 : Op ι) := by
  have e : eig a ≤ tr H • (1 : ι → ℝ) := by
    intro i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,tr_eig a]
    exact single_le_sum (f := eig a) (fun j _ => eig_nonneg a j) (mem_univ i)
  simpa only [act_eig,map_smul,map_one] using act_mono a e

include a in
/-- A positive matrix of zero trace vanishes (eq:variational). -/
lemma zero_mass (h : tr H = 0) : H = 0 :=
  le_antisymm (by simpa only [h,zero_smul] using le_mass a) a

omit [DecidableEq ι] in
/-- The real trace is continuous (eq:variational). -/
lemma cont_trace : Continuous (tr (ι := ι)) := (Ramp.traceC (ι := ι)).continuous

/-- Positive matrices with a fixed trace upper bound form a compact set (eq:variational). -/
lemma compact_mass (r : ℝ) :
    IsCompact {X : Op ι | 0 ≤ X ∧ tr X ≤ r} := by
  letI : CStarAlgebra (Op ι) := {}
  have c := isCompact_closedBall (0 : Op ι) ‖r • (1 : Op ι)‖
  apply c.of_isClosed_subset
  · exact IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_le cont_trace continuous_const)
  · intro X h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le h.1
      ((le_mass h.1).trans (smul_le_smul_of_nonneg_right h.2 zero_le_one))

#print axioms compact_mass
#print axioms zero_mass
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
