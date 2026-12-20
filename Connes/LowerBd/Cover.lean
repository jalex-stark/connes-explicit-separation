import Connes.LowerBd.Three

/-!
# From failed deterministic assignments to loss

Each selected answer is charged for its forbidden events. The three rows
can have different finite index types. Bob need not have few questions or answers.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A B C Y D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype Y] [Fintype D]

/-- One row coupled to Bob's measurement family, with an allowance for losing events. -/
structure Ledger (F : Y → Row D H) (L : ℝ) (A : Type*) [Fintype A] where
  row : Row A H
  comm : ∀ a y d, Commute (row.op a) ((F y).op d)
  cost : A → Y → D → ℝ
  nn : ∀ a y d, 0 ≤ cost a y d
  bound : ∑ a, ∑ y, ∑ d, cost a y d ≤ L

variable {F : Y → Row D H} {L : ℝ}
variable (P : Ledger F L A) (Q : Ledger F L B) (R : Ledger F L C)

/-- Cost of all forbidden replies associated with one answer. -/
def Ledger.debit (a : A) : ℝ := ∑ y, ∑ d, P.cost a y d

theorem Ledger.debit_le : ∑ a, P.debit a ≤ L := P.bound

theorem Ledger.one_question (a : A) (y : Y) : ∑ d, P.cost a y d ≤ P.debit a :=
  single_le_sum (f := fun z => ∑ d, P.cost a z d)
    (fun z _ => sum_nonneg fun d _ => P.nn a z d) (mem_univ y)

/-- A reply whose entire probability is charged to the selected answer. -/
def Ledger.fails (u : H) (a : A) (y : Y) (d : D) : Prop :=
  sq (P.row.op a * (F y).op d) u ≤ P.cost a y d

/-- For any choice of answers there is a question defeating all possible replies. -/
def Obstructs (u : H) : Prop :=
  ∀ a b c, ∃ y, ∀ d, P.fails u a y d ∨ Q.fails u b y d ∨ R.fails u c y d

theorem Ledger.amp_le {u : H} {a : A} {y : Y} {d : D} (h : P.fails u a y d) :
    sq ((F y).op d) (P.row.op a u) ≤ P.cost a y d :=
  ((P.row.effect a).sandwich ((F y).pos d) (P.comm a y d) u).trans h

theorem single_reply {K s : ℝ} (hk : 0 ≤ K) (hs : 0 ≤ s)
    (u : H) (a : A) (b : B) (c : C) (y : Y) (d : D)
    (h : P.fails u a y d ∨ Q.fails u b y d ∨ R.fails u c y d) :
    -(K^2 * (P.cost a y d + (1+s)^2 * Q.cost b y d + s^2 * R.cost c y d)) ≤
      test K (P.row.op a * (F y).op d) u (liftVec R.row s c (Q.row.op b u))
        ((s : ℂ) • R.row.op c u) := by
  have ht := (P.row.effect a).prod ((F y).pos d) (P.comm a y d)
  have hf := (P.row.effect a).prod_le ((F y).pos d) (P.comm a y d)
  have ha := P.nn a y d
  have hb := mul_nonneg (sq_nonneg (1+s)) (Q.nn b y d)
  have hc := mul_nonneg (sq_nonneg s) (R.nn c y d)
  rcases h with h | h | h
  · refine le_trans ?_ (test_left ht hk _ _ _)
    apply neg_le_neg
    exact mul_le_mul_of_nonneg_left (h.trans (by linarith only [hb, hc])) (sq_nonneg K)
  · refine le_trans ?_ (test_middle ht hk _ _ _)
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    apply (sq_mono hf _).trans
    apply ((R.row.effect c).affine ((F y).pos d) (R.comm c y d) _ hs).trans
    exact (mul_le_mul_of_nonneg_left (Q.amp_le h) (sq_nonneg (1+s))).trans
      (by linarith only [ha, hc])
  · refine le_trans ?_ (test_right ht hk _ _ _)
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
    apply (sq_mono hf _).trans
    rw [sq_smul]
    exact (mul_le_mul_of_nonneg_left (R.amp_le h) (sq_nonneg s)).trans
      (by linarith only [ha, hb])

theorem one_triple {K s : ℝ} (hk : 0 ≤ K) (hs : 0 ≤ s)
    (u : H) (ho : Obstructs P Q R u) (a : A) (b : B) (c : C) :
    -(K^2 * (P.debit a + (1+s)^2 * Q.debit b + s^2 * R.debit c)) ≤
      test K (P.row.op a) u (liftVec R.row s c (Q.row.op b u)) ((s : ℂ) • R.row.op c u) := by
  obtain ⟨y, hy⟩ := ho a b c
  have h := sum_le_sum (s := univ) fun d _ =>
    single_reply P Q R hk hs u a b c y d (hy d)
  simp only [test_sum, ← mul_sum, (F y).total, mul_one, sum_neg_distrib,
    sum_add_distrib] at h
  refine le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))) h
  exact add_le_add (add_le_add (P.one_question a y)
    (mul_le_mul_of_nonneg_left (Q.one_question b y) (sq_nonneg (1+s))))
      (mul_le_mul_of_nonneg_left (R.one_question c y) (sq_nonneg s))

theorem sum_debits (s : ℝ) :
    (∑ c, ∑ b, ∑ a, (P.debit a + (1+s)^2 * Q.debit b + s^2 * R.debit c)) ≤
      (Fintype.card B * (Fintype.card C : ℝ) +
        (1+s)^2 * Fintype.card A * Fintype.card C +
        s^2 * Fintype.card A * Fintype.card B) * L := by
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have h₀ := mul_le_mul_of_nonneg_left P.debit_le
    (by positivity : (0 : ℝ) ≤ Fintype.card C * (Fintype.card B : ℝ))
  have h₁ := mul_le_mul_of_nonneg_left Q.debit_le
    (by positivity : (0 : ℝ) ≤ (1+s)^2 * Fintype.card A * Fintype.card C)
  have h₂ := mul_le_mul_of_nonneg_left R.debit_le
    (by positivity : (0 : ℝ) ≤ s^2 * Fintype.card A * Fintype.card B)
  linarith only [h₀, h₁, h₂]

/-- A lower bound on the total test in terms of the cost available per row. -/
theorem cover_lower {K s : ℝ} (hk : 0 ≤ K) (hs : 0 ≤ s) (u : H) (ho : Obstructs P Q R u) :
    -(K^2 * ((Fintype.card B * (Fintype.card C : ℝ) +
        (1+s)^2 * Fintype.card A * Fintype.card C +
        s^2 * Fintype.card A * Fintype.card B) * L)) ≤
      totalTest Q.row R.row K s u := by
  have h := sum_le_sum (s := univ) fun c _ => sum_le_sum (s := univ) fun b _ =>
    sum_le_sum (s := univ) fun a _ => one_triple P Q R hk hs u ho a b c
  simp only [test_sum, P.row.total, sum_neg_distrib, ← mul_sum] at h
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (sum_debits P Q R s) (sq_nonneg K))).trans h

/-- Three rows, two of width at most three. The first width is unrestricted. -/
theorem ternary_cost (u : H) (hu : sq 1 u = 1) (hl : 0 ≤ L) (ho : Obstructs P Q R u)
    (hr : 1 ≤ Fintype.card A) (hm : Fintype.card B ≤ 3) (hn : Fintype.card C ≤ 3) :
    1 ≤ 8316 * Fintype.card A * L := by
  have h := (cover_lower P Q R (K := 66) (s := 2) (by norm_num) (by norm_num) u ho).trans
    (ternary_deficit Q.row R.row u hu hm hn)
  have ha : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast hr
  have hb : (Fintype.card B : ℝ) ≤ 3 := by exact_mod_cast hm
  have hc : (Fintype.card C : ℝ) ≤ 3 := by exact_mod_cast hn
  have hbc := mul_le_mul hb hc (Nat.cast_nonneg _) (by norm_num)
  have hab := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  have hac := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  linarith only [h, mul_le_mul_of_nonneg_right hbc hl, mul_le_mul_of_nonneg_right ha hl,
    mul_le_mul_of_nonneg_right hab hl, mul_le_mul_of_nonneg_right hac hl]

/-- The same estimate with two and eight answers on the last two rows. -/
theorem mixed_cost (u : H) (hu : sq 1 u = 1) (hl : 0 ≤ L) (ho : Obstructs P Q R u)
    (hm : Fintype.card B ≤ 2) (hn : Fintype.card C ≤ 8) :
    1 ≤ 460 * (16 + 146 * Fintype.card A) * L := by
  have h := (cover_lower P Q R (K := 230) (s := 3) (by norm_num) (by norm_num) u ho).trans
    (mixed_deficit Q.row R.row u hu hm hn)
  have hb : (Fintype.card B : ℝ) ≤ 2 := by exact_mod_cast hm
  have hc : (Fintype.card C : ℝ) ≤ 8 := by exact_mod_cast hn
  have hbc := mul_le_mul hb hc (Nat.cast_nonneg _) (by norm_num)
  have hab := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  have hac := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  linarith only [h, mul_le_mul_of_nonneg_right hbc hl, mul_le_mul_of_nonneg_right hab hl,
    mul_le_mul_of_nonneg_right hac hl]

end
end MIPStar.LowerBd
