import Connes.FiniteRules
import Deprecated.Connes.BinaryScore.Interface

/-! ECHO §1. Retain a two-answer copy of each event of a grouped
measurement. Alice and Bob need not have the same output alphabet. -/
namespace MIPStar.Connes.Echo
open FiniteSpec Finset
noncomputable section

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] {n m a : ℕ}

abbrev Query (n m a : ℕ) := Fin m ⊕ Fin n × Fin a

def target : Query n m a → Fin m ⊕ Fin n
  | .inl y => .inl y
  | .inr q => .inr q.1

variable (S : CoStrategy (Fin n) (Fin m ⊕ Fin n) I I H)
    (f : Fin n → I → Fin a) (g : Fin m → I → Fin 2) (e : Bool ≃ Fin 2)

def answer : Query n m a → I → Fin 2
  | .inl y => g y
  | .inr q => fun j => e (decide (f q.1 j = q.2))

def strategy : CoStrategy (Fin n) (Query n m a) (Fin a) (Fin 2) H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := collect (f x) (S.alice x)
  bob y := collect (answer f g e y) (S.bob (target y))
  alice_pos _ := collect_pos _ _ (S.alice_pos _)
  bob_pos _ := collect_pos _ _ (S.bob_pos _)
  alice_sum _ := (collect_sum _ _).trans (S.alice_sum _)
  bob_sum _ := (collect_sum _ _).trans (S.bob_sum _)
  comm x y u v := by
    simp only [collect,sum_mul,mul_sum,S.comm]
    exact sum_comm

theorem zero (x : Fin n) (y : Query n m a) (u : Fin a) (v : Fin 2)
    (h : ∀ i j, f x i = u → answer f g e y j = v →
      S.alice x i (S.bob (target y) j S.ψ) = 0) :
    (strategy S f g e).corr x y u v = 0 := by
  have t : collect (f x) (S.alice x) u
      (collect (answer f g e y) (S.bob (target y)) v S.ψ) = 0 := by
    simp only [collect,ContinuousLinearMap.sum_apply,map_sum]
    exact sum_eq_zero fun j hj => sum_eq_zero fun i hi =>
      h i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  simp only [CoStrategy.corr,strategy,t,inner_zero_right,Complex.zero_re]

theorem copy (h : ∀ x i j, i ≠ j → S.alice x i (S.bob (.inr x) j S.ψ) = 0)
    (x : Fin n) (i u : Fin a) (v : Fin 2) (d : decide (u = i) ≠ e.symm v) :
    (strategy S f g e).corr x (.inr (x,i)) u v = 0 := by
  apply zero
  intro r s p b
  apply h x r s
  rintro rfl
  change e (decide (f x r = i)) = v at b
  exact d (by rw [← b,e.symm_apply_apply,p])

#print axioms zero
#print axioms copy
end
end MIPStar.Connes.Echo
