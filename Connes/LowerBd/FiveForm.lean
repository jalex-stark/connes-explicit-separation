import Connes.LowerBd.FiveWords

/-!
# Word moments on an additive group

Positive real forms suffice for the integer squares. No completeness or
nondegeneracy of a form is used here.
-/

namespace MIPStar.LowerBd.Five
noncomputable section

/-- Positive semidefinite, symmetric, biadditive real form. -/
structure Form (V : Type*) [AddCommGroup V] where
  b : V → V → ℝ
  symm : ∀ u v, b u v = b v u
  add : ∀ u v w, b (u+v) w = b u w + b v w
  pos : ∀ u, 0 ≤ b u u

variable {V : Type*} [AddCommGroup V]

namespace Form

variable (F : Form V)

theorem zero (v : V) : F.b 0 v = 0 := by
  have h := F.add 0 0 v
  rw [zero_add] at h
  linarith only [h]

theorem neg (x y : V) : F.b (-x) y = - F.b x y := by
  have h := F.add (-x) x y
  rw [neg_add_cancel, F.zero] at h
  linarith only [h]

theorem neg' (x y : V) : F.b x (-y) = - F.b x y := by
  rw [F.symm, F.neg, F.symm]

theorem add' (x y z : V) : F.b x (y+z) = F.b x y + F.b x z := by
  rw [F.symm, F.add, F.symm y, F.symm z]

theorem sub (x y z : V) : F.b (x-y) z = F.b x z - F.b y z := by
  rw [sub_eq_add_neg, F.add, F.neg, sub_eq_add_neg]

theorem sub' (x y z : V) : F.b x (y-z) = F.b x y - F.b x z := by
  rw [sub_eq_add_neg, F.add', F.neg', sub_eq_add_neg]

theorem scale (x y : V) (k : ℤ) : F.b (k • x) y = k * F.b x y := by
  let g : V →+ ℝ := ⟨⟨fun u => F.b u y, F.zero y⟩, fun u v => F.add u v y⟩
  exact (map_zsmul g k x).trans (zsmul_eq_mul _ _)

theorem scale' (x y : V) (k : ℤ) : F.b x (k • y) = k * F.b x y := by
  rw [F.symm, F.scale, F.symm]

theorem estimate (u v : V) (k : ℤ) :
    |2 * k * F.b u v| ≤ F.b u u + (k : ℝ)^2 * F.b v v := by
  have h := F.pos (u - k • v)
  have e := F.pos (u + k • v)
  rw [F.sub, F.sub', F.sub', F.scale, F.scale, F.scale', F.scale', F.symm v u] at h
  rw [F.add, F.add', F.add', F.scale, F.scale, F.scale', F.scale', F.symm v u] at e
  exact abs_le.mpr ⟨by linarith only [e], by linarith only [h]⟩

/-- A finite integer Gram expression is nonnegative. -/
theorem gram {α : Type*} (p : List α) (v : α → V) (c : α → ℤ) :
    0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * F.b (v i) (v j) := by
  let a := fun i => c i • v i
  have expand (l : List α) (u : V) :
      F.b (l.map a).sum u = acc l (fun i => c i * F.b (v i) u) := by
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, F.zero, acc_nil]
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, F.add, ih, acc_cons]
      exact congrArg (· + _) (F.scale _ _ _)
  have expand' (i : α) (l : List α) :
      (c i : ℝ) * F.b (v i) (l.map a).sum =
        acc l fun j => ((c i*c j : ℤ) : ℝ) * F.b (v i) (v j) := by
    induction l with
    | nil =>
      rw [List.map_nil, List.sum_nil, F.symm, F.zero, mul_zero, acc_nil]
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, F.add', mul_add, ih, acc_cons, Int.cast_mul]
      simp only [a, F.scale', mul_assoc]
  have h := F.pos (p.map a).sum
  rw [expand] at h
  simpa only [expand'] using h

end Form

/-- Realized generators preserve negation and square to the identity. -/
structure Letters (V : Type*) [AddCommGroup V] where
  op : J → V → V
  inv : ∀ j u, op j (op j u) = u
  neg : ∀ j u, op j (-u) = - op j u

/-- Each generator is symmetric for the given form. -/
def Sym (F : Form V) (X : Letters V) := ∀ j u v, F.b (X.op j u) v = F.b u (X.op j v)

/-- Evaluation of one word, with the last letter acting first. -/
def act (X : Letters V) : Word → V → V
  | [], u => u
  | j :: w, u => X.op j (act X w u)

variable (X : Letters V) (w : Word) (u v : V)

theorem act_append (z : Word) : act X (w ++ z) u = act X w (act X z u) := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.cons_append, act, act, ih]

theorem act_neg : act X w (-u) = -act X w u := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [act, ih, X.neg, act]

theorem act_inv : act X w.reverse (act X w u) = u := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [List.reverse_cons, act_append, act, act, act, X.inv, ih]

variable {X} {F : Form V}

theorem Sym.reverse (h : Sym F X) (w : Word) (u v : V) :
    F.b (act X w u) v = F.b u (act X w.reverse v) := by
  induction w generalizing v with
  | nil => rfl
  | cons j w ih =>
    rw [act, h j, ih, List.reverse_cons, act_append]
    rfl

theorem Sym.iso (h : Sym F X) (w : Word) (u : V) :
    F.b (act X w u) (act X w u) = F.b u u := by
  rw [h.reverse, act_inv]

theorem Sym.bounded (h : Sym F X) (w : Word) (u : V) :
    |F.b u (act X w u)| ≤ F.b u u := by
  have e := F.estimate u (act X w u) 1
  rw [h.iso, Int.cast_one, one_pow, mul_one, one_mul, abs_mul, abs_of_pos (by norm_num :
    (0:ℝ) < 2)] at e
  linarith only [e]

/-- Integer Gram inequality after an arbitrary relabeling. -/
theorem Sym.gram (h : Sym F X) (u : V) (π : J → J)
    {α : Type*} (p : List α) (w : α → Word) (c : α → ℤ) :
    0 ≤ acc p fun i => acc p fun j =>
      ((c i * c j : ℤ) : ℝ) * F.b u (act X (((w i).reverse ++ w j).map π) u) := by
  have e := F.gram p (fun i => act X ((w i).map π) u) c
  simpa only [h.reverse, List.map_append, List.map_reverse, act_append] using e

end
end MIPStar.LowerBd.Five
