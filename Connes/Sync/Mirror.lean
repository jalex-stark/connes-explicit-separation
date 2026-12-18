module

public import Connes.FiniteSpec
public import Connes.FiniteGrouping

@[expose] public section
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
      rw [← map_sum,← _root_.sum_apply,S.bob_sum,ContinuousLinearMap.one_apply]
    _ = S.alice q i (S.bob q i S.ψ) :=
      sum_eq_single i (fun j _ e => h q i j e.symm) (fun e => False.elim (e (mem_univ i)))
    _ = ∑ j, S.alice q j (S.bob q i S.ψ) :=
      (sum_eq_single i (fun j _ e => h q j i e) (fun e => False.elim (e (mem_univ i)))).symm
    _ = S.bob q i S.ψ := by
      rw [← _root_.sum_apply,S.alice_sum,ContinuousLinearMap.one_apply]

theorem same_corr (h : Copies S) (q t : Z) (i j : I) :
    S.corr q t i j = S.corr t q j i := by
  simp only [CoStrategy.corr,← (S.alice_pos q i).inner_left_eq_inner_right,
    ← (S.alice_pos t j).inner_left_eq_inner_right,mirror S h]
  rw [← inner_conj_symm,Complex.conj_re]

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

/-- Each raw event with a forbidden grouped answer has probability zero. -/
theorem grouped (s : FiniteSpec n m a b X Y) (x : X → Z) (y : Y → Z)
    (f : X → I → Fin a) (g : Y → I → Fin b) (pos : 0 < s.pairs.length)
    (ok : ∀ p q i j, s.test p q (f p i) (g q j) = false → S.corr (x p) (y q) i j = 0) :
    s.game.coValue = 1 := by
  apply s.perfect (s.group (pull S x y) f g) pos
  intro p q _ u v e
  simp only [CoStrategy.corr,FiniteSpec.group,pull,Equiv.symm_apply_apply,FiniteSpec.collect,
    _root_.sum_apply,map_sum,inner_sum,Complex.re_sum]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  exact ok _ _ _ _ (by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,e])

end
end MIPStar.Connes.Sync
