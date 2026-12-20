import Connes.GapFormal.AveragePrice
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Dinur/paper/costdecode.tex sec:label, trace optimization.
Compactness of finite outcome POVMs in each dimension. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 350000

open scoped Classical
namespace Optimize
open HS Channel
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open scoped Matrix.Norms.L2Operator

/-- Trace reward of a family of measurement effects (sec:label). -/
def objective (D E : A → Op ι) := ∑ a, tr (E a * D a)

/-- Families of positive effects summing to the identity (sec:label). -/
def domain (A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι] : Set (A → Op ι) :=
  {E | (∀ a, 0 ≤ E a) ∧ ∑ a, E a = 1}

/-- The finite dimensional POVM domain is compact (sec:label). -/
lemma compact : IsCompact (domain A ι) := by
  letI : CStarAlgebra (Op ι) := {}
  let C := Metric.closedBall (0 : Op ι) ‖(1:Op ι)‖
  have c : IsCompact C := isCompact_closedBall _ _
  apply (isCompact_univ_pi (fun _ : A => c)).of_isClosed_subset
  · change IsClosed ({E : A → Op ι | ∀ a, 0 ≤ E a} ∩ {E | ∑ a, E a = 1})
    apply IsClosed.inter
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    · exact isClosed_eq (by fun_prop) continuous_const
  · intro E h a _
    rw [show C = _ from rfl,Metric.mem_closedBall,dist_zero_right]
    have ha : E a ≤ 1 := (single_le_sum (f:=E) (fun b _ => h.1 b)
      (mem_univ a)).trans_eq h.2
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (h.1 a) ha

omit [DecidableEq ι] in
/-- The trace reward is continuous in the measurement (sec:label). -/
lemma continuous_objective (D : A → Op ι) : Continuous (objective D) := by
  unfold objective tr Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  fun_prop

/-- Optimality among all feasible measurements (sec:label). -/
def Best (D : A → Op ι) (T : POVM A ι) : Prop :=
  ∀ E ∈ domain A ι, objective D E ≤ objective D T.E

/-- Some feasible POVM attains the maximum trace reward (sec:label). -/
theorem attained [Nonempty A] (D : A → Op ι) : ∃ T, Best D T := by
  let a := Classical.arbitrary A
  have g : (domain A ι).Nonempty := by
    refine ⟨fun b => if b = a then 1 else 0,fun b => ?_,by simp⟩
    by_cases e : b = a <;> simp [e]
  obtain ⟨E,h,e⟩ := compact.exists_isMaxOn g (continuous_objective D).continuousOn
  exact ⟨⟨E,fun a => (h.1 a).posSemidef,h.2⟩,fun _ he => e he⟩

#print axioms compact
#print axioms attained
end Optimize
end MIPStar.GapFormal.ScalePrice
