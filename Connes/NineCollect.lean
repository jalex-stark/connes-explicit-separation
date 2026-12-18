module

public import Connes.FiniteGrouping
public import Connes.SquareScore

@[expose] public section
/-! NINE §6. Local compression of any perfect commuting strategy
on a uniform table. It suffices to have zero correlations on the
forbidden pairs before regrouping. -/
namespace MIPStar.Connes.Nine
open FiniteSpec Finset
open scoped InnerProductSpace
noncomputable section

variable {X Y A B H : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n m : ℕ} (S : CoStrategy X Y A B H) (f : X → A → Fin n) (g : Y → B → Fin m)

def compress : CoStrategy X Y (Fin n) (Fin m) H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := collect (f x) (S.alice x)
  bob y := collect (g y) (S.bob y)
  alice_pos _ := collect_pos _ _ (S.alice_pos _)
  bob_pos _ := collect_pos _ _ (S.bob_pos _)
  alice_sum _ := (collect_sum _ _).trans (S.alice_sum _)
  bob_sum _ := (collect_sum _ _).trans (S.bob_sum _)
  comm x y u v := by
    simp only [collect,sum_mul,mul_sum,S.comm]
    exact sum_comm

omit [Fintype X] [Fintype Y] in
theorem grouped (x : X) (y : Y) (a : Fin n) (b : Fin m)
    (h : ∀ u v, f x u = a → g y v = b → S.corr x y u v = 0) :
    (compress S f g).corr x y a b = 0 := by
  simp only [CoStrategy.corr,compress,collect,_root_.sum_apply,map_sum,
    inner_sum,Complex.re_sum]
  refine sum_eq_zero fun v hv => sum_eq_zero fun u hu => ?_
  exact h _ _ (mem_filter.mp hu).2 (mem_filter.mp hv).2

theorem regroup (G : Game X Y (Fin n) (Fin m)) (hw : G.total ≠ 0)
    (h : ∀ x y u v, G.V x y (f x u) (g y v) = false → S.corr x y u v = 0) :
    G.coValue = 1 := by
  have e : G.winProb (compress S f g).corr = 1 := by
    apply Square.perfect_score hw (compress S f g).corr_isProb
    intro x y _ a b t
    apply grouped
    intro u v d q
    exact h x y u v (by rwa [d,q])
  exact le_antisymm G.coValue_le_one (e.ge.trans (G.le_coValue _))

#print axioms regroup
end
end MIPStar.Connes.Nine
