import Connes.LowerBd.FiveData

/-!
# Checking one triangle of the symmetric Gram matrix

The finite sum is split into small blocks so the kernel never has to
normalize the entire data set in a single declaration.
-/

namespace MIPStar.LowerBd.Five
noncomputable section

/-- Structural equality on finite coefficient trees. -/
def Table.sameTree : Table → Table → Bool
  | .empty, .empty => true
  | .node k a b c d e, .node l f g h i j =>
    k == l && sameTree a f && sameTree b g && sameTree c h && sameTree d i && sameTree e j
  | _, _ => false

theorem Table.eq_of_sameTree {p q : Table} (h : p.sameTree q) : p = q := by
  induction p generalizing q with
  | empty =>
    cases q with
    | empty => rfl
    | node => simp only [sameTree, Bool.false_eq_true] at h
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp only [sameTree, Bool.false_eq_true] at h
    | node l f g z i j =>
      simp only [sameTree, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
      rw [ha h₁, hb h₂, hc h₃, hd h₄, he h₅]

theorem acc_swap {α β : Type*} (p : List α) (q : List β) (f : α → β → ℝ) :
    acc p (fun i => acc q (f i)) = acc q (fun j => acc p (fun i => f i j)) := by
  induction p with
  | nil => simp [acc]
  | cons i p ih => simp only [acc_cons, acc_add, ih]

theorem acc_append {α : Type*} (p q : List α) (f : α → ℝ) :
    acc (p ++ q) f = acc p f + acc q f := by
  simp only [acc, List.map_append, List.sum_append]

variable {m : Word → ℝ} {E : ℝ}

theorem Law.gram_swap (h : Law m) (p q : List Column) :
    (rect p q).eval m = (rect q p).eval m := by
  have e (a b : Column) :
      (dot a b : ℝ) * m (a.word.reverse ++ b.word) =
      (dot b a : ℝ) * m (b.word.reverse ++ a.word) := by
    have he : dot a b = dot b a := by unfold dot; ring
    rw [he, ← h.rev (a.word.reverse ++ b.word), List.reverse_append, List.reverse_reverse]
  simp only [rect, Table.eval_collect, Table.eval_term h]
  rw [acc_swap]
  apply congrArg (acc q)
  funext b
  apply congrArg (acc p)
  funext a
  exact e a b

theorem rect_left (m : Word → ℝ) (p q r : List Column) :
    (rect (p++q) r).eval m = (rect p r).eval m + (rect q r).eval m := by
  simp only [rect, Table.eval_collect, acc_append]

theorem rect_right (m : Word → ℝ) (p q r : List Column) :
    (rect p (q++r)).eval m = (rect p q).eval m + (rect p r).eval m := by
  simp only [rect, Table.eval_collect, acc_append, acc_add]

/-- Off-diagonal terms in one block row. -/
def band (p : List Column) : List (List Column) → Table
  | [] => .empty
  | q :: qs => (rect p q).plus (band p qs)

theorem eval_band (m : Word → ℝ) (p : List Column) (qs : List (List Column)) :
    (band p qs).eval m = (rect p qs.flatten).eval m := by
  induction qs with
  | nil =>
    simp only [band, Table.eval, List.flatten_nil, rect, Table.eval_collect, acc_nil]
    simp [acc]
  | cons q qs ih => rw [band, Table.eval_plus, ih, List.flatten_cons, rect_right]

/-- Only upper blocks are computed. -/
def triangle : List (List Column) → Table
  | [] => .empty
  | p :: ps =>
    let t := band p ps
    ((rect p p).plus (t.plus t)).plus (triangle ps)

theorem Law.eval_triangle (h : Law m) (ps : List (List Column)) :
    (triangle ps).eval m = (rect ps.flatten ps.flatten).eval m := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatten_cons, rect_left, rect_right, rect_right, h.gram_swap ps.flatten p]
    simp only [triangle, Table.eval_plus, eval_band, ih]
    ring

/-- The same decomposition on the parity side has no quadratic cross terms. -/
def offsets : List (List Entry) → Table
  | [] => .empty
  | q :: qs => (Table.collect subtract q).plus (offsets qs)

theorem eval_offsets (m : Word → ℝ) (qs : List (List Entry)) :
    (offsets qs).eval m = (Table.collect subtract qs.flatten).eval m := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [offsets, Table.eval_plus, ih, List.flatten_cons]
    simp only [Table.eval_collect, acc_append]

/-- The numerical certificate criterion for blocks. -/
theorem Bounds.blocks (h : Bounds m E) (p : List (List Column)) (q : List (List Entry))
    (ho : q.flatten.all (fun t => oddWord t.1))
    (hw : weight q.flatten ≤ 200000000000000000)
    (hc : ((triangle p).plus (offsets q)).cap ≤ -100000000000000)
    (he : 0 ≤ E) : m [] ≤ 2000 * E := by
  have hm := (abs_nonneg _).trans (h.bounded [])
  have hw' : (weight q.flatten : ℝ) ≤ 200000000000000000 := by exact_mod_cast hw
  have hc' : (((triangle p).plus (offsets q)).cap : ℝ) ≤ -100000000000000 :=
    by exact_mod_cast hc
  have ht := (Table.eval_cap _ m h.bounded).trans (mul_le_mul_of_nonneg_right hc' hm)
  rw [Table.eval_plus, h.toLaw.eval_triangle, eval_offsets] at ht
  linarith only [ht, h.positive p.flatten, h.all_rels q.flatten ho,
    mul_le_mul_of_nonneg_right hw' he]

end
end MIPStar.LowerBd.Five
