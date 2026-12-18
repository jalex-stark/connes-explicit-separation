module

public import Connes.Binary.Swap

@[expose] public section
/-! The loss at all outcomes incident to a fixed Alice literal.
The swapped form gives the analogous decomposition on Bob's side. -/
namespace MIPStar.Connes.Binary

noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {p : Corr X Y A B} {W : ℝ}

/-- Joint loss at all outcomes using a specific Alice question and answer. -/
def incident (G : Game X Y A B) (p : Corr X Y A B) (x : X) (a : A) :=
  ∑ y, ∑ b, charge G p x y a b

theorem incident_nonneg (G : Game X Y A B) (hp : p.IsProb) (x a) :
    0 ≤ incident G p x a :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun b _ => charge_nonneg G hp x y a b

theorem incident_total (G : Game X Y A B) (hp : p.IsProb) :
    ∑ x, ∑ a, incident G p x a ≤ 1 - G.winProb p := by
  refine le_trans (le_of_eq ?_) (charges G hp)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  rfl

theorem incident_row (G : Game X Y A B) (hp : p.IsProb) (x y a) :
    ∑ b, charge G p x y a b ≤ incident G p x a :=
  Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun b _ =>
    charge_nonneg G hp x y a b) (Finset.mem_univ y)

theorem Forbidden.le_incident {x y a b} (h : Forbidden G x y a b)
    (w : Budget G W) (hp : p.IsProb) : p x y a b ≤ W * incident G p x a :=
  (h.le_charge w hp).trans (mul_le_mul_of_nonneg_left
    (single_sum (fun y b => charge_nonneg G hp x y a b) y b) w.pos.le)

omit [Fintype A] [Fintype B] in
theorem Forbidden.swap {x y a b} (h : Forbidden G x y a b) :
    Forbidden (Binary.swap G) y x b a := by
  refine ⟨?_,h.2⟩
  rw [swap_μ]
  exact h.1

#print axioms incident_total

end
end MIPStar.Connes.Binary
