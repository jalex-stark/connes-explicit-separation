import Connes.LowerBd.FiveTable

/-!
# Soundness of the integer certificate

We store the five factors by column. Neither eigenvalues nor numerical
optimization enter the checker.
-/

namespace MIPStar.LowerBd.Five
noncomputable section

/-- A word and its five coefficients, one in each of the five squares. -/
structure Column where
  word : Word
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

/-- Inner product of the two integer columns. -/
def dot (u v : Column) : ℤ := u.a*v.a + u.b*v.b + u.c*v.c + u.d*v.d + u.e*v.e

/-- The Gram terms from a rectangle of columns. -/
def rect (p q : List Column) : Table :=
  Table.collect (fun a => Table.collect (fun b =>
    Table.term (a.word.reverse ++ b.word) (dot a b)) q) p

/-- An odd-multiplicity letter can be witnessed by the finite search. -/
def oddWord (w : Word) : Bool :=
  let test := fun (i : J) => w.count i % 2 == 1
  test 0 || test 1 || test 2 || test 3 || test 4

theorem oddWord_sound (w : Word) (h : oddWord w) : ∃ i : J, Odd (w.count i) := by
  simp only [oddWord, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h
  · exact ⟨0, Nat.odd_iff.mpr h⟩
  · exact ⟨1, Nat.odd_iff.mpr h⟩
  · exact ⟨2, Nat.odd_iff.mpr h⟩
  · exact ⟨3, Nat.odd_iff.mpr h⟩
  · exact ⟨4, Nat.odd_iff.mpr h⟩

/-- Subtract an integer multiple of a parity relation. -/
def subtract (t : Entry) : Table :=
  let c := fun i : J => Table.term (t.1.map (Equiv.swap 0 i)) (-t.2)
  ((((c 0).plus (c 1)).plus (c 2)).plus (c 3)).plus (c 4)

/-- Cost of using the parity relations at an approximate strategy. -/
def weight : List Entry → ℤ
  | [] => 0
  | i :: l => |i.2| + weight l

variable {m : Word → ℝ} {E : ℝ}

theorem Bounds.positive (h : Bounds m E) (p : List Column) :
    0 ≤ (rect p p).eval m := by
  simp only [rect, Table.eval_collect, Table.eval_term h.toLaw, dot, Int.cast_add,
    add_mul, acc_add]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (h.gram p Column.word Column.a) (h.gram p Column.word Column.b))
    (h.gram p Column.word Column.c)) (h.gram p Column.word Column.d))
    (h.gram p Column.word Column.e)

theorem Bounds.one_rel (h : Bounds m E) (t : Entry) (ho : oddWord t.1) :
    -((|t.2| : ℤ) : ℝ)*E ≤ (subtract t).eval m := by
  have e := h.parity t.1 (oddWord_sound _ ho)
  have hu := (le_abs_self ((t.2 : ℝ) * ∑ i : J, m (t.1.map (Equiv.swap 0 i)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left e (abs_nonneg _)))
  have he : ∀ f : J → ℝ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
    intro f
    rw [show (Finset.univ : Finset J) = {0,1,2,3,4} by decide]
    simp only [Finset.sum_insert (by decide : (0:J) ∉ ({1,2,3,4} : Finset J)),
      Finset.sum_insert (by decide : (1:J) ∉ ({2,3,4} : Finset J)),
      Finset.sum_insert (by decide : (2:J) ∉ ({3,4} : Finset J)),
      Finset.sum_insert (by decide : (3:J) ∉ ({4} : Finset J)), Finset.sum_singleton,
      add_assoc]
  rw [he] at hu
  simp only [subtract, Table.eval_plus, Table.eval_term h.toLaw, Int.cast_abs, Int.cast_neg]
  linarith only [hu]

theorem Bounds.all_rels (h : Bounds m E) (q : List Entry)
    (ho : q.all (fun t => oddWord t.1)) :
    -(weight q : ℝ)*E ≤ (Table.collect subtract q).eval m := by
  induction q with
  | nil => simp only [weight, Int.cast_zero, neg_zero, zero_mul, Table.collect,
      Table.eval, le_refl]
  | cons t q ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ho
    rw [weight, Int.cast_add, neg_add, add_mul, Table.collect, Table.eval_plus]
    exact add_le_add (h.one_rel t ho.1) (ih ho.2)

/-- A strictly negative bound on the signed coefficient sum forces a positive error. -/
theorem Bounds.certificate (h : Bounds m E) (p : List Column) (q : List Entry)
    (ho : q.all (fun t => oddWord t.1))
    (hw : weight q ≤ 200000000000000000)
    (hc : ((rect p p).plus (Table.collect subtract q)).cap ≤ -100000000000000)
    (he : 0 ≤ E) : m [] ≤ 2000 * E := by
  have hm := (abs_nonneg _).trans (h.bounded [])
  have hw' : (weight q : ℝ) ≤ 200000000000000000 := by exact_mod_cast hw
  have hc' : (((rect p p).plus (Table.collect subtract q)).cap : ℝ) ≤ -100000000000000 :=
    by exact_mod_cast hc
  have ht := (Table.eval_cap _ m h.bounded).trans (mul_le_mul_of_nonneg_right hc' hm)
  rw [Table.eval_plus] at ht
  linarith only [ht, h.positive p, h.all_rels q ho, mul_le_mul_of_nonneg_right hw' he]

end
end MIPStar.LowerBd.Five
