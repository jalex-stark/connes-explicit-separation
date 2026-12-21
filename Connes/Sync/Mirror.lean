import Connes.FiniteSpec
import Connes.FiniteGrouping

/-! If the two copies agree on the state, every correlation is symmetric.
This is enough to pass both orientations after arbitrary grouping. -/
namespace MIPStar.Connes.Sync

open Finset
open scoped InnerProductSpace
noncomputable section
variable {H Z X Y I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype I] {n m a b : ℕ}
  (S : CoStrategy Z Z I I H)

/-- The off-diagonal vectors vanish for two copies of each question. -/
def Copies : Prop :=
  ∀ q i j, i ≠ j → S.alice q i (S.bob q j S.ψ) = 0

theorem mirror (h : Copies S) (q : Z) (i : I) :
    S.alice q i S.ψ = S.bob q i S.ψ := by
  classical
  calc
    S.alice q i S.ψ = ∑ j, S.alice q i (S.bob q j S.ψ) := by
      rw [← map_sum,← ContinuousLinearMap.sum_apply,S.bob_sum,ContinuousLinearMap.one_apply]
    _ = S.alice q i (S.bob q i S.ψ) :=
      sum_eq_single i (fun j _ e => h q i j e.symm) (fun e => False.elim (e (mem_univ i)))
    _ = ∑ j, S.alice q j (S.bob q i S.ψ) :=
      (sum_eq_single i (fun j _ e => h q j i e) (fun e => False.elim (e (mem_univ i)))).symm
    _ = S.bob q i S.ψ := by
      rw [← ContinuousLinearMap.sum_apply,S.alice_sum,ContinuousLinearMap.one_apply]

theorem diag_corr (h : Copies S) (q : Z) {i j : I} (e : i ≠ j) :
    S.corr q q i j = 0 := by
  rw [CoStrategy.corr,h _ _ _ e,inner_zero_right,Complex.zero_re]

def pull (x : X → Z) (y : Y → Z) : CoStrategy X Y I I H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice i := S.alice (x i)
  bob j := S.bob (y j)
  alice_pos _ := S.alice_pos _
  bob_pos _ := S.bob_pos _
  alice_sum _ := S.alice_sum _
  bob_sum _ := S.bob_sum _
  comm _ _ := S.comm _ _

end
end MIPStar.Connes.Sync
