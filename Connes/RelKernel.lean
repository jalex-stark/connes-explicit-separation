module

public import Connes.Circuit
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.IntervalCases

@[expose] public section
/-! A kernel checker for products of conjugates of the literal relators from Circuit.lean.
No table produced outside Lean is trusted by this implication. -/
namespace MIPStar.ConnesRel

open ConnesCircuit
variable {G : Type*} [Group G] {l : ℕ → G} {j a b : G} {u v w : List ℕ}

/-- Only the initial twelve entries are used. -/
def clip (l : ℕ → G) (n : ℕ) : G := if n < 12 then l n else 1

/-- The free involution reducer. An output letter is cancelled only against itself. -/
def push (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | x :: xs => if i == x then xs else i :: x :: xs

/-- Cancel adjacent pairs. This need not be a complete group decision procedure. -/
def red (w : List ℕ) : List ℕ := w.foldr push []

/-- The group element denoted by a word. -/
def eval (l : ℕ → G) (w : List ℕ) : G := (w.map (clip l)).prod

theorem ev_cons (i : ℕ) : eval l (i :: w) = clip l i * eval l w := rfl
theorem ev_nil : eval l [] = 1 := rfl
theorem ev_append : eval l (u ++ v) = eval l u * eval l v := by
  simp only [eval, List.map_append, List.prod_append]

private theorem twice (h : Relators l j) (i : ℕ) : clip l i * clip l i = 1 := by
  unfold clip
  split
  · interval_cases i
    · exact h.s0
    · exact h.s1
    · exact h.s2
    · exact h.s3
    · exact h.s4
    · exact h.s5
    · exact h.s6
    · exact h.s7
    · exact h.s8
    · exact h.s9
    · exact h.s10
    · exact h.s11
  · exact one_mul _

theorem ev_reverse (h : Relators l j) (w : List ℕ) : eval l w.reverse = (eval l w)⁻¹ := by
  induction w with
  | nil => simp [ev_nil]
  | cons i w ih =>
    rw [List.reverse_cons, ev_append, ih, ev_cons, ev_cons, ev_nil, mul_one,
      mul_inv_rev, inv_eq_of_mul_eq_one_right (twice h i)]

private theorem ev_push (h : Relators l j) (i : ℕ) (w : List ℕ) :
    eval l (push i w) = clip l i * eval l w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    by_cases e : i = x
    · subst x
      simp only [push, beq_self_eq_true, ↓reduceIte, ev_cons, ← mul_assoc, twice h, one_mul]
    · simp [push, e, ev_cons]

/-- Free pair reduction is sound for the proposed twelve entries. -/
theorem ev_red (h : Relators l j) (w : List ℕ) : eval l (red w) = eval l w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change eval l (push i (red w)) = _
    rw [ev_push h, ih, ev_cons]

/-- Explicit spelling of an expression. -/
def Mark (l : ℕ → G) (w : List ℕ) (x : G) : Prop := eval l w = x

theorem token (l : ℕ → G) (w : List ℕ) : Mark l w (eval l w) := rfl
theorem unit (l : ℕ → G) : Mark l [] 1 := rfl
theorem Mark.mul (p : Mark l u a) (q : Mark l v b) : Mark l (u ++ v) (a*b) :=
  ev_append.trans (congrArg₂ (· * ·) p q)
theorem Mark.rev (h : Relators l j) (p : Mark l u a) : Mark l u.reverse a⁻¹ :=
  (ev_reverse h _).trans (congrArg Inv.inv p)
theorem Mark.ad (h : Relators l j) (p : Mark l u a) (q : Mark l v b) :
    Mark l (u ++ v ++ u.reverse) (MulAut.conj a b) :=
  (p.mul q).mul (p.rev h)

/-- Group commutator convention used throughout the paper. -/
def cm (a b : G) : G := a*b*a⁻¹*b⁻¹

theorem Mark.cm (h : Relators l j) (p : Mark l u a) (q : Mark l v b) :
    Mark l (u ++ v ++ u.reverse ++ v.reverse) (ConnesRel.cm a b) :=
  (p.ad h q).mul (q.rev h)

theorem Mark.pow (p : Mark l u a) (k : ℕ) :
    Mark l (List.flatten (List.replicate k u)) (a^k) := by
  induction k with
  | zero => simp [Mark, ev_nil]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, pow_succ']
    exact p.mul ih

theorem Mark.flip (h : Relators l j) (p : Mark l u 1) : Mark l u.reverse 1 := by
  simpa only [inv_one] using p.rev h

theorem Mark.join (p : Mark l u 1) (q : Mark l v 1) : Mark l (u ++ v) 1 := by
  simpa only [mul_one] using p.mul q

theorem Mark.shift (h : Relators l j) (c : List ℕ) (p : Mark l u 1) :
    Mark l (c ++ u ++ c.reverse) 1 := by
  simpa only [map_one] using (token l c).ad h p

/-- Soundness of the free-word certificate for an equality. -/
theorem certify (h : Relators l j) (p : Mark l u a) (q : Mark l v b) (z : Mark l w 1)
    (e : red (u ++ v.reverse) = red w) : a = b := by
  apply mul_inv_eq_one.mp
  exact ((show eval l (u ++ v.reverse) = a * b⁻¹ from p.mul (q.rev h)).symm.trans
    ((ev_red h _).symm.trans ((congrArg (eval l) e).trans ((ev_red h _).trans z))))

theorem central (h : Relators l j) (hj : ∀ g : G, j * g = g * j) (hj2 : j*j = 1)
    (z : Mark l w j) (c : List ℕ) (flip : Bool) :
    Mark l (c ++ (if flip then w.reverse else w) ++ c.reverse) j := by
  have hw : Mark l (if flip then w.reverse else w) j := by
    cases flip
    · exact z
    · simpa only [ite_true, inv_eq_of_mul_eq_one_right hj2] using z.rev h
  simpa only [MulAut.conj_apply, ← hj, mul_assoc, mul_inv_cancel, mul_one] using
    (token l c).ad h hw

theorem odd (h : Relators l j) (p : Mark l u a) (q : Mark l v j)
    (e : red u = red v) : a = j :=
  (show eval l u = a from p).symm.trans
    ((ev_red h _).symm.trans ((congrArg (eval l) e).trans ((ev_red h _).trans q)))

end MIPStar.ConnesRel
