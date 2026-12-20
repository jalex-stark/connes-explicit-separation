import Connes.LowerBd.Games

/-!
# Using different answer counts in a fixed-alphabet game

A label stands for a group of answers. Its representative may only add wins.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {X Y A B I J K : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [Fintype I] [Fintype J] [Fintype K] {G : Game X Y A B} {W : ℝ}

/-- Group Alice's answers on one question into classes with safe representatives. -/
structure Labels (G : Game X Y A B) (x : X) (I : Type*) where
  key : A → I
  pick : I → A
  safe : ∀ a y b, Bad G x y (pick (key a)) b → Bad G x y a b

/-- Keep the original alphabet. -/
def literal (G : Game X Y A B) (x : X) : Labels G x A :=
  ⟨id, id, fun _ _ _ h => h⟩

variable {x z t : X} {E : Type*} [AddCommMonoid E]

/-- Sum over one fiber of a finite partition. -/
def groupSum (f : A → I) (v : A → E) (i : I) : E := by
  classical
  exact ∑ a, if f a = i then v a else 0

theorem group_total (f : A → I) (v : A → E) : ∑ i, groupSum f v i = ∑ a, v a := by
  classical
  unfold groupSum
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem group_nonneg (f : A → I) (v : A → ℝ) (h : ∀ a, 0 ≤ v a) (i : I) :
    0 ≤ groupSum f v i := by
  apply sum_nonneg
  intro a _
  split
  · exact h a
  · exact le_rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : CoStrategy X Y A B H) (l : Labels G x I)

/-- The grouped Alice measurement. -/
def grouped : Row I H where
  op := groupSum l.key (S.alice x)
  pos i := by
    apply (ContinuousLinearMap.nonneg_iff_isPositive _).mp
    apply sum_nonneg
    intro a _
    split
    · exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (S.alice_pos x a)
    · exact le_rfl
  total := (group_total _ _).trans (S.alice_sum x)

omit [Fintype I] in
theorem group_comm (i : I) (y : Y) (b : B) :
    Commute (groupSum l.key (S.alice x) i) (S.bob y b) := by
  classical
  unfold Commute SemiconjBy groupSum
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  split
  · exact S.comm x y a b
  · rw [zero_mul, mul_zero]

/-- Charge all losing answers in each fiber. -/
def account (hw : Scale G W) : Ledger (bob S) (W*(1-G.winProb S.corr)) I where
  row := grouped S l
  comm := group_comm S l
  cost i y b := groupSum l.key (fun a => fee G W S.corr x a y b) i
  nn i y b := group_nonneg _ _ (fun a => fee_nonneg hw S.corr_isProb x a y b) i
  bound := by
    rw [sum_comm]
    simp only [show ∀ y, (∑ i, ∑ b, groupSum l.key
        (fun a => fee G W S.corr x a y b) i) =
        ∑ b, ∑ a, fee G W S.corr x a y b from fun y => by
          rw [sum_comm]
          simp only [group_total]]
    apply le_trans _ (row_fees hw S.corr_isProb x)
    rw [sum_comm (s := (univ : Finset A))]
    apply le_of_eq
    exact sum_congr rfl fun _ _ => sum_comm

/-- If the representative loses, its whole fiber is charged. -/
theorem account_fails (hw : Scale G W) {i : I} {y : Y} {b : B}
    (h : Bad G x y (l.pick i) b) : (account S l hw).fails S.ψ i y b := by
  classical
  change sq (groupSum l.key (S.alice x) i * S.bob y b) S.ψ ≤
    groupSum l.key (fun a => fee G W S.corr x a y b) i
  unfold groupSum
  rw [sum_mul, ← sq_sum]
  apply sum_le_sum
  intro a _
  by_cases e : l.key a = i
  · rw [if_pos e, if_pos e]
    exact (l.safe a y b (e.symm ▸ h)).cover hw S.corr_isProb
  · rw [if_neg e, if_neg e, zero_mul]
    simp only [sq, bil, ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re,
      le_refl]

/-- A covering list need not be injective. -/
def ThreeRows (x z t : X) : Prop := ∀ i, i = x ∨ i = z ∨ i = t

theorem blocked_three (ht : G.total ≠ 0) (hn : ¬ Winner G) (h : ThreeRows x z t)
    (a c d : A) :
    ∃ y, ∀ b, Bad G x y a b ∨ Bad G z y c b ∨ Bad G t y d b := by
  by_contra! q
  choose g hg using q
  have e : ∀ i, ∃ a, ∀ y, ¬ Bad G i y a (g y) := by
    intro i
    rcases h i with rfl | rfl | rfl
    · exact ⟨a, fun y => (hg y).1⟩
    · exact ⟨c, fun y => (hg y).2.1⟩
    · exact ⟨d, fun y => (hg y).2.2⟩
  choose f hf using e
  exact hn (winner_of_safe ht f g hf)

theorem account_obstruction (q : Labels G z J) (r : Labels G t K) (hw : Scale G W)
    (ht : G.total ≠ 0) (hn : ¬ Winner G) (h : ThreeRows x z t) :
    Obstructs (account S l hw) (account S q hw) (account S r hw) S.ψ := by
  intro a b c
  obtain ⟨y, hy⟩ := blocked_three ht hn h (l.pick a) (q.pick b) (r.pick c)
  refine ⟨y, fun d => ?_⟩
  rcases hy d with e | e | e
  · exact .inl (account_fails S l hw e)
  · exact .inr (.inl (account_fails S q hw e))
  · exact .inr (.inr (account_fails S r hw e))

/-- Some question defeats all candidate answers in a proposed list if no winner exists. -/
theorem blocked_list {I : Type*} {x : I → X} (hx : Function.Surjective x)
    (ht : G.total ≠ 0) (hn : ¬ Winner G) (a : I → A) :
    ∃ y, ∀ b, ∃ i, Bad G (x i) y (a i) b := by
  by_contra! h
  choose g hg using h
  have e : ∀ t, ∃ a, ∀ y, ¬ Bad G t y a (g y) := fun t =>
    let ⟨i, hi⟩ := hx t; ⟨a i, fun y => hi ▸ hg y i⟩
  choose f hf using e
  exact hn (winner_of_safe ht f g hf)

theorem Ledger.reply_cost {D : Type*} [Fintype D] {F : Y → Row D H} {L : ℝ}
    (P : Ledger F L A) (a : A) (y : Y) : ∑ d, P.cost a y d ≤ L :=
  (P.one_question a y).trans ((single_le_sum (fun a _ => sum_nonneg fun y _ =>
    sum_nonneg fun d _ => P.nn a y d) (mem_univ a)).trans P.debit_le)

/-- Cover a possibly shorter alphabet by a list of k questions. -/
theorem cover_fin {n k : ℕ} (hp : 0 < n) (hn : n ≤ k) :
    ∃ f : Fin k → Fin n, Function.Surjective f :=
  ⟨fun i => ⟨min i.val (n-1), by omega⟩, fun j => ⟨⟨j.val, by omega⟩, by simp only [Fin.ext_iff]; omega⟩⟩

/-- Pad an answer alphabet with zero effects. -/
def pad {n k : ℕ} {G : Game X Y (Fin n) B} (hp : 0 < n) (hn : n ≤ k) (x : X) :
    Labels G x (Fin k) where
  key a := ⟨a.val, by omega⟩
  pick b := ⟨min b.val (n-1), by omega⟩
  safe a y b h := by
    have he : (⟨min a.val (n-1), by omega⟩ : Fin n) = a := by simp only [Fin.ext_iff]; omega
    rwa [he] at h

end
end MIPStar.LowerBd
