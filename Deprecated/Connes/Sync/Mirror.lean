import Connes.Sync.Mirror
import Deprecated.Connes.SquareGame

/-! Declarations formerly in `Connes.Sync.Mirror` that no main theorem uses. -/

/-! If the two copies agree on the state, every correlation is symmetric.
This is enough to pass both orientations after arbitrary grouping. -/
namespace MIPStar.Connes.Sync

open Finset
open scoped InnerProductSpace
noncomputable section
variable {H Z X Y I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype I] {n m a b : ℕ}
  (S : CoStrategy Z Z I I H)

theorem same_corr (h : Copies S) (q t : Z) (i j : I) :
    S.corr q t i j = S.corr t q j i := by
  simp only [CoStrategy.corr,← (S.alice_pos q i).inner_left_eq_inner_right,
    ← (S.alice_pos t j).inner_left_eq_inner_right,mirror S h]
  rw [← inner_conj_symm,Complex.conj_re]

/-- Each raw event with a forbidden grouped answer has probability zero. -/
theorem grouped (s : FiniteSpec n m a b X Y) (x : X → Z) (y : Y → Z)
    (f : X → I → Fin a) (g : Y → I → Fin b) (pos : 0 < s.pairs.length)
    (ok : ∀ p q i j, s.test p q (f p i) (g q j) = false → S.corr (x p) (y q) i j = 0) :
    s.game.coValue = 1 := by
  apply s.perfect (s.group (pull S x y) f g) pos
  intro p q _ u v e
  simp only [CoStrategy.corr,FiniteSpec.group,pull,Equiv.symm_apply_apply,FiniteSpec.collect,
    ContinuousLinearMap.sum_apply,map_sum,inner_sum,Complex.re_sum]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  exact ok _ _ _ _ (by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,e])

end
end MIPStar.Connes.Sync
