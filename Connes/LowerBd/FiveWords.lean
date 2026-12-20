import LeanMipstar.Game.Basic

/-!
# Conditional word relations for five binary questions

The integer certificate needs only reversal, cancellation, letter symmetry,
the distinguished letter at an endpoint, and elementary inequalities on moments.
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

variable {m : Word → ℝ}

/-- Prefix a letter, cancelling a repeated neighbor. -/
def push (a : J) : Word → Word
  | [] => [a]
  | b :: w => if a = b then w else a :: b :: w

/-- Delete adjacent repeats. -/
def red : Word → Word
  | [] => []
  | a :: w => push a (red w)

theorem Law.push_eq (h : Law m) (v : Word) (a : J) (w : Word) :
    m (v ++ push a w) = m (v ++ a :: w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases e : a = b
    · subst b
      rw [push, if_pos rfl, h.erase]
    · rw [push, if_neg e]

theorem Law.red_eq (h : Law m) (w v : Word) : m (v ++ red w) = m (v ++ w) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    rw [red, h.push_eq]
    simpa only [List.append_assoc, List.singleton_append] using ih (v ++ [a])

/-- First letter at or above a threshold. If none occurs, do nothing. -/
def first (a : J) : Word → J
  | [] => a
  | b :: w => if a ≤ b then b else first a w

theorem first_ge (a : J) (w : Word) : a ≤ first a w := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [first]
    split
    · assumption
    · exact ih

/-- Move the next previously unnamed letter into position a. -/
def nameAt (a : J) (w : Word) := w.map (Equiv.swap a (first a w))

theorem Law.name_eq (h : Law m) {a : J} (ha : 0 < a) (w : Word) :
    m (nameAt a w) = m w := by
  apply h.symm
  rw [Equiv.swap_apply_def, if_neg ha.ne, if_neg (ha.trans_le (first_ge a w)).ne]

/-- Reindex nonzero letters in order of appearance. -/
def ren (w : Word) : Word := nameAt 3 (nameAt 2 (nameAt 1 w))

theorem Law.ren_eq (h : Law m) (w : Word) : m (ren w) = m w := by
  rw [ren, h.name_eq (by decide : (0:J) < 3), h.name_eq (by decide : (0:J) < 2),
    h.name_eq (by decide : (0:J) < 1)]

/-- A small lexicographic comparison, used only to select a representative. -/
def before : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: w, b :: v => if a = b then before w v else decide (a < b)

/-- Choose a representative using both possible orientations. -/
def orient (w : Word) : Word :=
  let a := ren w
  let b := ren w.reverse
  if before a b then a else b

theorem Law.orient_eq (h : Law m) (w : Word) : m (orient w) = m w := by
  unfold orient
  dsimp only
  split
  · exact h.ren_eq w
  · rw [h.ren_eq, h.rev]

/-- One word with its integer coefficient. -/
abbrev Entry := Word × ℤ

/-- Value of a term at a real moment functional. -/
def value (m : Word → ℝ) (t : Entry) := (t.2 : ℝ) * m t.1

/-- Strip a distinguished endpoint and reverse. -/
def strip (v : Entry) : Entry :=
  match v.1 with
  | [] => ([], v.2)
  | b :: w => if b = 0 then (w.reverse, -v.2) else ((b :: w).reverse, v.2)

theorem Law.strip_eq (h : Law m) (v : Entry) : value m (strip v) = value m v := by
  obtain ⟨w, c⟩ := v
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases hb : b = 0
    · subst b
      simp only [strip, if_true, value, Int.cast_neg, h.rev, h.head, neg_mul, mul_neg]
    · simp only [strip, if_neg hb, value, h.rev]

/-- The representative used to collect the coefficients of the certificate. -/
def normalize (w : Word) (c : ℤ) : Entry :=
  let v := strip (strip (red w, c))
  (orient v.1, v.2)

theorem Law.normalize_eq (h : Law m) (w : Word) (c : ℤ) :
    value m (normalize w c) = (c : ℝ) * m w := by
  unfold normalize value
  dsimp only
  rw [h.orient_eq]
  change value m (strip (strip (red w, c))) = _
  rw [h.strip_eq, h.strip_eq]
  exact congrArg (fun z => (c : ℝ) * z) (h.red_eq w [])

end
end MIPStar.LowerBd.Five
