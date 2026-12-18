module

public import LeanMipstar.Game.Basic

@[expose] public section
/-! LINEAR §2. Relate a bound on the score to a bound on every losing
event, and prove the converse statement at zero loss. -/
namespace MIPStar.Connes.Square

open Finset
noncomputable section

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {p : Corr X Y A B}

/-- A single summand of a nonnegative double sum. -/
theorem at_le {f : X → Y → ℝ} (h : ∀ x y, 0 ≤ f x y) (x : X) (y : Y) :
    f x y ≤ ∑ x, ∑ y, f x y :=
  le_trans (single_le_sum (f := f x) (fun z _ => h x z) (mem_univ y))
    (single_le_sum (fun u _ => sum_nonneg fun v _ => h u v) (mem_univ x))

def missProb (G : Game X Y A B) (p : Corr X Y A B) (x : X) (y : Y) :=
  ∑ a, ∑ b, if G.V x y a b then 0 else p x y a b

omit [Fintype X] [Fintype Y] in
theorem miss_nonneg (hp : p.IsProb) (x : X) (y : Y) : 0 ≤ missProb G p x y :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => ite_nonneg le_rfl (hp.nonneg x y a b)

/-- Sum over just the losing outcomes. -/
theorem all_misses (hG : G.total ≠ 0) (hp : p.IsProb) :
    ∑ x, ∑ y, G.μ x y * missProb G p x y = 1 - G.winProb p := by
  rw [eq_sub_iff_add_eq, Game.winProb,← G.sum_μ hG,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [← mul_add,missProb,← sum_add_distrib]
  have h : ∀ a b, (if G.V x y a b then 0 else p x y a b) +
      (if G.V x y a b then p x y a b else 0) = p x y a b := by
    intro a b
    split <;> simp
  simp only [← sum_add_distrib,h,hp.sum_eq_one,mul_one]

theorem event_le (hG : G.total ≠ 0) (hp : p.IsProb) (x : X) (y : Y) (a : A) (b : B)
    (bad : G.V x y a b = false) :
    G.μ x y * p x y a b ≤ 1 - G.winProb p := by
  rw [← all_misses hG hp]
  apply le_trans _ (at_le (fun u v => mul_nonneg (G.μ_nonneg u v) (miss_nonneg hp u v)) x y)
  apply mul_le_mul_of_nonneg_left _ (G.μ_nonneg _ _)
  have h := at_le (f := fun a b => if G.V x y a b then 0 else p x y a b)
    (fun i j => ite_nonneg le_rfl (hp.nonneg _ _ i j)) a b
  simpa only [missProb,bad,Bool.false_eq_true,ite_false] using h

theorem perfect_score (hG : G.total ≠ 0) (hp : p.IsProb)
    (h : ∀ x y, 0 < G.w x y → ∀ a b, G.V x y a b = false → p x y a b = 0) :
    G.winProb p = 1 := by
  have q := all_misses hG hp
  have zero : ∀ x y, G.μ x y * missProb G p x y = 0 := by
    intro x y
    rcases (G.w_nonneg x y).eq_or_lt with e|e
    · simp only [Game.μ,← e,zero_div,zero_mul]
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    cases t : G.V x y a b with
    | true => rfl
    | false => exact h x y e a b t
  simp only [zero,sum_const_zero] at q
  exact (sub_eq_zero.mp q.symm).symm

#print axioms event_le
#print axioms perfect_score

end
end MIPStar.Connes.Square
