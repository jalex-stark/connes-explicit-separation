import Connes.GapFormal.RestoreLift

/-! costdirections.tex. Substitute univariate paths in individually bounded functions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Wire Curve Finset Polynomial
open scoped Polynomial Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F I J : Type} [Field F] {n m : ℕ}
open SumTest


namespace SumTest.Degree
variable [DecidableEq I]

/-- Require a uniform degree bound along each coordinate axis (sec:directions). -/
def axes (n : ℕ) (f : (I → F) → F) : Prop :=
  ∀ (i : I) (x : I → F), Degree n (fun t => f (Function.update x i t))

variable (E : Fin (n+1) ↪ F) {f : (I → F) → F}
include E

/-- Bound the substituted degree by the number of varying coordinates (sec:directions). -/
lemma substitute_aux (h : axes n f) (S : Finset I) (x : F → I → F)
    (g : ∀ i, Degree m (fun t => x t i)) (u : ∀ i, i ∉ S → ∀ t, x t i = x 0 i) :
    Degree (#S*(n*m)) (fun t => f (x t)) := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    have e : ∀ t, x t = x 0 := fun t => funext fun i => u i (notMem_empty _) t
    simp only [e]
    exact Degree.const _ _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    have a (y : F) : Degree (#S*(n*m)) (fun t => f (Function.update (x t) i y)) := by
      refine ih (fun t => Function.update (x t) i y) ?_ ?_
      · intro j
        by_cases r : j = i
        · subst j; simp only [Function.update_self]; exact Degree.const _ _
        simp only [Function.update_of_ne r]
        exact g j
      · intro j r t
        by_cases k : j = i
        · subst j; simp
        simp only [Function.update_of_ne k]
        exact u j (by simp [r,k]) t
    simpa only [Function.update_eq_self] using step E
      (fun t y => f (Function.update (x t) i y)) (fun t => x t i)
      (fun t => h i (x t)) (g i) a

/-- Substitute polynomial paths in all coordinate positions (sec:directions). -/
theorem substitute [Fintype I] (h : axes n f) (x : F → I → F)
    (g : ∀ i, Degree m (fun t => x t i)) :
    Degree (Fintype.card I*(n*m)) (fun t => f (x t)) := by
  simpa only [card_univ] using substitute_aux E h univ x g
    (fun i hi => False.elim (hi (mem_univ _)))

#print axioms substitute
end SumTest.Degree
end MIPStar.GapFormal.ScalePrice
