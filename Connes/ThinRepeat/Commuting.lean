import LeanMipstar.Rep.Relabel

/-! Local input-dependent relabelling of a commuting strategy. The grouping argument follows FiniteGrouping.lean. -/
namespace MIPStar.Connes.ThinRepeat

open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

variable {X Y A B U V I J : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [Fintype I] [Fintype J]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [DecidableEq I] [DecidableEq J]
  (S : CoStrategy X Y A B H) (l : U → X) (r : V → Y)
  (f : U → A → I) (g : V → B → J)

def cmap : CoStrategy U V I J H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice u i := ∑ a ∈ Finset.univ.filter (fun a => f u a = i), S.alice (l u) a
  bob v j := ∑ b ∈ Finset.univ.filter (fun b => g v b = j), S.bob (r v) b
  alice_pos u _ := ContinuousLinearMap.isPositive_sum _ (fun a _ => S.alice_pos _ a)
  bob_pos v _ := ContinuousLinearMap.isPositive_sum _ (fun b _ => S.bob_pos _ b)
  alice_sum u := (Finset.sum_fiberwise _ _ _).trans (S.alice_sum _)
  bob_sum v := (Finset.sum_fiberwise _ _ _).trans (S.bob_sum _)
  comm u v i j := by
    simp only [Finset.sum_mul,Finset.mul_sum,S.comm]
    exact Finset.sum_comm

theorem cmap_corr (u : U) (v : V) (i : I) (j : J) :
    (cmap S l r f g).corr u v i j =
      ∑ a ∈ Finset.univ.filter (fun a => f u a = i),
        ∑ b ∈ Finset.univ.filter (fun b => g v b = j), S.corr (l u) (r v) a b := by
  simp only [CoStrategy.corr,cmap,ContinuousLinearMap.sum_apply,map_sum,
    inner_sum,Complex.re_sum]
  exact Finset.sum_comm

end

end MIPStar.Connes.ThinRepeat
