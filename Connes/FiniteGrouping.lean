module

public import Connes.FiniteSpec

@[expose] public section
/-! Local deterministic relabelling of any commuting strategy.
We keep the raw strategy on the original question types and convert
both the questions and the answers when compiling the finite test. -/
namespace MIPStar.Connes.FiniteSpec

open Finset
open scoped InnerProductSpace
noncomputable section

variable {H X Y I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [Fintype J] {n m a b : ℕ}

def collect (f : I → Fin a) (P : I → H →L[ℂ] H) (u : Fin a) :=
  ∑ i ∈ univ.filter (fun i => f i = u), P i

omit [CompleteSpace H] in
theorem collect_pos (f : I → Fin a) (P : I → H →L[ℂ] H) (h : ∀ i, (P i).IsPositive)
    (u : Fin a) : (collect f P u).IsPositive :=
  ContinuousLinearMap.isPositive_sum _ (fun i _ => h i)

omit [CompleteSpace H] in
theorem collect_sum (f : I → Fin a) (P : I → H →L[ℂ] H) :
    ∑ u, collect f P u = ∑ i, P i := by
  simp only [collect,sum_filter]
  rw [sum_comm]
  simp

variable (s : FiniteSpec n m a b X Y) (S : CoStrategy X Y I J H)
    (f : X → I → Fin a) (g : Y → J → Fin b)

def group : CoStrategy (Fin n) (Fin m) (Fin a) (Fin b) H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := collect (f (s.x.symm x)) (S.alice (s.x.symm x))
  bob y := collect (g (s.y.symm y)) (S.bob (s.y.symm y))
  alice_pos _ := collect_pos _ _ (S.alice_pos _)
  bob_pos _ := collect_pos _ _ (S.bob_pos _)
  alice_sum x := (collect_sum _ _).trans (S.alice_sum _)
  bob_sum y := (collect_sum _ _).trans (S.bob_sum _)
  comm x y u v := by
    simp only [collect,sum_mul,mul_sum,S.comm]
    exact sum_comm

/-- It suffices to annihilate each pair of ungrouped outcomes on the vector. -/
theorem group_perfect (h : 0 < s.pairs.length)
    (ok : ∀ x y i j, s.test x y (f x i) (g y j) = false →
      S.alice x i (S.bob y j S.ψ) = 0) : s.game.coValue = 1 := by
  apply s.perfect (s.group S f g) h
  intro x y _ u v t
  have e : collect (f x) (S.alice x) u (collect (g y) (S.bob y) v S.ψ) = 0 := by
    simp only [collect,_root_.sum_apply,map_sum]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    exact ok _ _ _ _ (by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,t])
  simp only [CoStrategy.corr,group,Equiv.symm_apply_apply,e,inner_zero_right,Complex.zero_re]

#print axioms group_perfect

end
end MIPStar.Connes.FiniteSpec
