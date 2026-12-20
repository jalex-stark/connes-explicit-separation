import Connes.GapFormal.StaticResult

/-! costflow.tex eq:rightenergy and costblock.tex eq:common.
The auxiliary action is a sub-POVM at each point, shared across
directions. The optimal action can omit its nullspace. -/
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

/-- Auxiliary point operators shared across all directions (eq:rightenergy). -/
abbrev Action (F ι : Type) := Point F → F → Op ι

/-- Closed constraint on the actions on the right (eq:rightenergy). -/
structure Valid (V : Action F ι) : Prop where
  pos : ∀ x a, 0 ≤ V x a
  cap : ∀ x, ∑ a, V x a ≤ 1

variable {V : Action F ι}

/-- The zero action is feasible (eq:rightenergy). -/
lemma zero_valid : Valid (0 : Action F ι) where
  pos _ _ := le_rfl
  cap _ := by simp

omit [Fintype ι] in
/-- Each feasible auxiliary effect is Hermitian (eq:rightenergy). -/
lemma Valid.herm (v : Valid V) (x : Point F) (a : F) :
    (V x a)ᴴ = V x a := (v.pos x a).posSemidef.isHermitian.eq

omit [Fintype ι] in
/-- Each auxiliary effect is at most the identity (eq:rightenergy). -/
lemma Valid.le (v : Valid V) (x : Point F) (a : F) : V x a ≤ 1 :=
  (single_le_sum (f := V x) (fun i _ => v.pos x i) (mem_univ a)).trans (v.cap x)

/-- The sum of auxiliary squares is at most the identity (eq:rightenergy). -/
lemma Valid.square (v : Valid V) (x : Point F) : ∑ a, V x a * V x a ≤ 1 := by
  refine le_trans (sum_le_sum fun a _ => ?_) (v.cap x)
  rw [← pow_two]
  exact sq_contr (v.pos x a) (v.le x a)

/-- The feasible common actions form a compact set (eq:rightenergy). -/
theorem compact_actions :
    IsCompact {V : Action F ι | Valid V} := by
  letI : CStarAlgebra (Op ι) := {}
  let C := Metric.closedBall (0 : Op ι) ‖(1:Op ι)‖
  have c : IsCompact C := isCompact_closedBall _ _
  apply (isCompact_univ_pi (fun _ : Point F =>
    isCompact_univ_pi (fun _ : F => c))).of_isClosed_subset
  · have e : {V : Action F ι | Valid V} =
        {V | ∀ x a, 0 ≤ V x a} ∩ {V | ∀ x, ∑ a, V x a ≤ 1} := by
      ext V
      exact ⟨fun g => ⟨g.pos,g.cap⟩,fun g => ⟨g.1,g.2⟩⟩
    rw [e]
    simp only [Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_le continuous_const (by fun_prop))
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
  · intro V h x _ a _
    rw [show C = _ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (h.pos x a) (h.le x a)

#print axioms compact_actions
#print axioms Valid.square
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
