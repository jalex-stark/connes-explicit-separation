import Connes.Dinur.BridgeJoin.Dominate

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! All-win is a subset of inspection success and of success of any
additional test at a prefix hit of the selected cell. -/

open scoped Classical
open BridgeFiber

variable {Ω I J L R X Y A B C : Type} [Fintype Ω] [Nonempty Ω]
  [Fintype L] [Fintype R] (T : Trial X Y A B C)
  (t : Targets (Flags Ω I J) L R X Y)
  (dl : I → L → X) (dr : J → R → Y)
  (α : Flags Ω I J → X → I → L → ℝ) (β : Flags Ω I J → Y → J → R → ℝ)

namespace Trial

theorem sub_chance
    (sel : ∀ ω i j l u x y, t (ω,i,j) l u x y → dl i l = x ∧ dr j u = y)
    (i : I) (j : J) (o : L → R → A) (p : R → L → B) :
    (if T.win dl dr i j o p then 1 else 0) ≤ chance (T.lhs t) (T.rhs t) i j o p := by
  unfold chance
  split
  next h =>
    simp only [T.tags_of_win t dl dr sel h, if_true, mul_one, fair_total]
    exact le_rfl
  next =>
    refine sum_nonneg fun ω _ => mul_nonneg (fair_nonneg _) ?_
    split <;> simp

theorem sub_joint
    (sel : ∀ ω i j l u x y, t (ω,i,j) l u x y → dl i l = x ∧ dr j u = y)
    (an : ∀ f x i l, 0 ≤ α f x i l) (bn : ∀ f y j u, 0 ≤ β f y j u)
    (atot : ∀ f x i, ∑ l, α f x i l = 1) (btot : ∀ f y j, ∑ u, β f y j u = 1)
    (hitA : ∀ f x i l, α f x i l ≠ 0 → dl i l = x)
    (hitB : ∀ f y j u, β f y j u ≠ 0 → dr j u = y)
    (x : X) (y : Y) (i : I) (j : J) (o : L → R → A) (p : R → L → B) :
    (if T.win dl dr i j o p then 1 else 0) ≤
      joint (T.lhs t) (T.rhs t) α β x y (T.extra x y) i j o p := by
  unfold joint
  split
  next h =>
    refine le_of_eq (Eq.symm (Eq.trans ?_ (fair_total Ω)))
    refine sum_congr rfl fun ω _ => ?_
    rw [if_pos (T.tags_of_win t dl dr sel h ω)]
    have hwin (l : L) (u : R) (hl : α (ω,i,j) x i l ≠ 0) (hu : β (ω,i,j) y j u ≠ 0) :
        T.extra x y (o l u) (p u l) = true := by
      rw [← hitA _ _ _ _ hl, ← hitB _ _ _ _ hu]
      exact ((@of_decide_eq_true _ (Classical.propDecidable _) h) l u).2
    have hk : kernel (T.lhs t) (T.rhs t) α β x y (T.extra x y) (ω,i,j) i j o p = 1 :=
      kernel_one (atot _ _ _) (btot _ _ _) (fun l u => T.extra x y (o l u) (p u l)) hwin
    rw [hk, mul_one]
  next =>
    refine sum_nonneg fun ω _ => mul_nonneg (fair_nonneg _) ?_
    split
    · refine sum_nonneg fun l _ => mul_nonneg (an _ _ _ _) ?_
      refine sum_nonneg fun u _ => mul_nonneg (bn _ _ _ _) ?_
      split <;> simp
    · exact le_rfl

end Trial
#print axioms Trial.sub_chance
#print axioms Trial.sub_joint
end MIPStar.Connes.Dinur.BridgeJoin
