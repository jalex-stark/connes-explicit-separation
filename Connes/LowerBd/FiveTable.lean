import Connes.LowerBd.FiveWords

/-!
# Kernel-evaluable coefficient collection

A finite prefix tree stores word coefficients. Its contribution at a moment
functional is computed recursively. The constant is kept with its sign in
the upper bound.
-/

namespace MIPStar.LowerBd.Five
noncomputable section

/-- A finite integer polynomial in letters 0 to 4. -/
inductive Table
  | empty
  | node (k : ℤ) (a b c d e : Table)

namespace Table

/-- Formal addition. -/
def plus : Table → Table → Table
  | .empty, q => q
  | p, .empty => p
  | .node k a b c d e, .node l f g h i j =>
    .node (k+l) (plus a f) (plus b g) (plus c h) (plus d i) (plus e j)

/-- Prepend a letter to every monomial. -/
def cons (i : J) (t : Table) : Table :=
  match i.val with
  | 0 => node 0 t empty empty empty empty
  | 1 => node 0 empty t empty empty empty
  | 2 => node 0 empty empty t empty empty
  | 3 => node 0 empty empty empty t empty
  | _ => node 0 empty empty empty empty t

/-- A single monomial. -/
def mono : Word → ℤ → Table
  | [], k => node k empty empty empty empty empty
  | i :: w, k => cons i (mono w k)

/-- Evaluate at an arbitrary function of words. -/
def eval : Table → (Word → ℝ) → ℝ
  | .empty, _ => 0
  | .node k a b c d e, m =>
    k * m [] + eval a (fun w => m (0::w)) + eval b (fun w => m (1::w)) +
      eval c (fun w => m (2::w)) + eval d (fun w => m (3::w)) + eval e (fun w => m (4::w))

theorem eval_plus (p q : Table) (m : Word → ℝ) :
    eval (plus p q) m = eval p m + eval q m := by
  induction p generalizing q m with
  | empty => simp only [plus, eval, zero_add]
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp only [plus, eval, add_zero]
    | node l f g h i j =>
      rw [plus, eval, ha, hb, hc, hd, he, eval, eval, Int.cast_add]
      ring

theorem eval_cons (i : J) (t : Table) (m : Word → ℝ) :
    eval (cons i t) m = eval t (fun w => m (i::w)) := by
  fin_cases i <;> norm_num [cons, eval] <;> rfl

theorem eval_mono (w : Word) (k : ℤ) (m : Word → ℝ) :
    eval (mono w k) m = (k : ℝ) * m w := by
  induction w generalizing m with
  | nil => simp only [mono, eval, add_zero]
  | cons i w ih => rw [mono, eval_cons, ih]

/-- Canonicalized one-term table. -/
def term (w : Word) (k : ℤ) : Table :=
  let z := normalize w k
  mono z.1 z.2

theorem eval_term {m : Word → ℝ} (h : Law m) (w : Word) (k : ℤ) :
    eval (term w k) m = (k : ℝ) * m w := by
  unfold term
  dsimp only
  rw [eval_mono]
  exact h.normalize_eq w k

/-- Absolute coefficient sum, including the constant. -/
def mass : Table → ℤ
  | .empty => 0
  | .node k a b c d e => |k| + mass a + mass b + mass c + mass d + mass e

/-- Keep the constant signed and bound all remaining moments by the state mass. -/
def cap : Table → ℤ
  | .empty => 0
  | .node k a b c d e => k + mass a + mass b + mass c + mass d + mass e

theorem eval_mass (p : Table) (m : Word → ℝ) (M : ℝ) (h : ∀ w, |m w| ≤ M) :
    eval p m ≤ (mass p : ℝ) * M := by
  induction p generalizing m with
  | empty => simp only [eval, mass, Int.cast_zero, zero_mul, le_refl]
  | node k a b c d e ha hb hc hd he =>
    rw [eval, mass]
    simp only [Int.cast_add, add_mul]
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_
      (ha _ fun _ => h _)) (hb _ fun _ => h _)) (hc _ fun _ => h _))
      (hd _ fun _ => h _)) (he _ fun _ => h _)
    have hh := (le_abs_self ((k : ℝ) * m [])).trans_eq (abs_mul _ _)
    rw [Int.cast_abs]
    exact hh.trans (mul_le_mul_of_nonneg_left (h []) (abs_nonneg _))

theorem eval_cap (p : Table) (m : Word → ℝ) (h : ∀ w, |m w| ≤ m []) :
    eval p m ≤ (cap p : ℝ) * m [] := by
  cases p with
  | empty => simp only [eval, cap, Int.cast_zero, zero_mul, le_refl]
  | node k a b c d e =>
    rw [eval, cap]
    simp only [Int.cast_add, add_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (eval_mass a _ _ fun _ => h _)) (eval_mass b _ _ fun _ => h _))
      (eval_mass c _ _ fun _ => h _)) (eval_mass d _ _ fun _ => h _))
      (eval_mass e _ _ fun _ => h _)

/-- Sum of the tables associated to an explicit list. -/
def collect {α : Type*} (f : α → Table) : List α → Table
  | [] => empty
  | x :: l => plus (f x) (collect f l)

theorem eval_collect {α : Type*} (f : α → Table) (l : List α) (m : Word → ℝ) :
    eval (collect f l) m = acc l (fun x => eval (f x) m) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [collect, eval_plus, ih, acc_cons]

end Table
end
end MIPStar.LowerBd.Five
