import LeanMipstar.Game.Basic

/-!
# Conditional word relations for five binary questions
-/

namespace MIPStar.LowerBd.Five
noncomputable section

/-- The distinguished position has label zero. -/
abbrev J := Fin 5

/-- Products of five involutions, with the empty product as identity. -/
abbrev Word := List J

/-- Finite sum over an explicit list, including multiplicities. -/
def acc {α : Type*} (p : List α) (f : α → ℝ) : ℝ := (p.map f).sum

theorem acc_nil {α : Type*} (f : α → ℝ) : acc [] f = 0 := rfl

theorem acc_cons {α : Type*} (x : α) (l : List α) (f : α → ℝ) :
    acc (x :: l) f = f x + acc l f := by simp only [acc, List.map_cons, List.sum_cons]

theorem acc_add {α : Type*} (l : List α) (f g : α → ℝ) :
    acc l (fun i => f i + g i) = acc l f + acc l g := by
  induction l with
  | nil => simp only [acc_nil, add_zero]
  | cons i l ih => rw [acc_cons, acc_cons, acc_cons, ih]; ring

theorem acc_finset {α β : Type*} [Fintype β] (l : List α) (f : α → β → ℝ) :
    acc l (fun i => ∑ j, f i j) = ∑ j, acc l (fun i => f i j) := by
  induction l with
  | nil => simp only [acc_nil, Finset.sum_const_zero]
  | cons i l ih => simp only [acc_cons, ih, Finset.sum_add_distrib]

/-- Structural equalities in an averaged conditional moment functional. -/
structure Law (m : Word → ℝ) : Prop where
  erase : ∀ (a : J) (v w : Word), m (v ++ a :: a :: w) = m (v ++ w)
  rev : ∀ w, m w.reverse = m w
  head : ∀ w, m (0 :: w) = -m w
  symm : ∀ (π : Equiv.Perm J), π 0 = 0 → ∀ w, m (w.map π) = m w

/-- Numerical hypotheses for the integer proof. -/
structure Bounds (m : Word → ℝ) (E : ℝ) : Prop extends Law m where
  bounded : ∀ w, |m w| ≤ m []
  parity : ∀ w : Word, (∃ j : J, Odd (w.count j)) →
    |∑ i : J, m (w.map (Equiv.swap 0 i))| ≤ E
  gram : ∀ {α : Type} (p : List α) (w : α → Word) (c : α → ℤ),
    0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * m ((w i).reverse ++ w j)

end
end MIPStar.LowerBd.Five
