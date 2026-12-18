module

public import Connes.Binary.BinaryAnswers
public import Connes.Binary.QuestionPair

@[expose] public section
/-! Explicit obstructions to perfect commuting versus finite-dimensional
separations for the trusted finite game description. -/
namespace MIPStar.Connes.Binary

noncomputable section

section General

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {W K : ℝ}

/-- At every trivial side the classical loss already gives the stronger estimate. -/
theorem trivial_gap {G : Game X Y A B} (w : Budget G W) (h : G.coValue ≤ G.cValue)
    (hm : 1 ≤ K) : Perfect G ∨ G.coValue ≤ 1 - 1 / (K * W) := by
  by_cases hn : Perfect G
  · exact .inl hn
  right
  exact (h.trans (classical_gap w hn)).trans
    (margin_mono w.pos (le_mul_of_one_le_left w.pos.le hm))

/-- Binary or smaller answer sets, with arbitrary finite question alphabets. -/
theorem small_answers {a b : ℕ} {G : Game X Y (Fin a) (Fin b)}
    (w : Budget G W) (ha : a ≤ 2) (hb : b ≤ 2) :
    Perfect G ∨ G.coValue ≤ 1 - 1 / (8 * count X Y * W) := by
  by_cases hx : a ≤ 1
  · exact trivial_gap w (singleton_left G (.inr (sub_fin hx))) (count_mul X Y)
  by_cases hy : b ≤ 1
  · exact trivial_gap w (singleton_right G (.inr (sub_fin hy))) (count_mul X Y)
  have ea : a = 2 := by omega
  have eb : b = 2 := by omega
  subst a b
  exact answer_gap w

/-- At most two Alice questions, with arbitrary finite answers for both sides. -/
theorem small_questions {n : ℕ} {G : Game (Fin n) Y A B}
    (w : Budget G W) (hx : n ≤ 2) :
    Perfect G ∨ G.coValue ≤ 1 - 1 / (2 * width (Fintype.card A)^2 * W) := by
  by_cases he : n ≤ 1
  · exact trivial_gap w (singleton_left G (.inl (sub_fin he))) (pair_multiplier _)
  have en : n = 2 := by omega
  subst n
  exact pair_gap w

end General

/-- Literal count used by the two-answer proof. -/
def symbols (C : CGame) := count (Fin C.nX) (Fin C.nY)

theorem symbols_eq (C : CGame) :
    symbols C = max 1 (2 * ((C.nX : ℝ) + C.nY)) := by
  simp only [symbols,count,Literal,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring

/-- With at most two answers on each side, the alternative to a perfect
deterministic strategy is a uniform quantitative commuting gap. -/
theorem binary_gap (C : CGame) (ha : C.nA ≤ 2) (hb : C.nB ≤ 2) :
    Perfect C.toGame ∨ C.coValue ≤ 1 - 1 / (8 * symbols C * weight C) :=
  small_answers (budget C) ha hb

/-- Two or fewer Alice questions. -/
theorem questions_left (C : CGame) (hx : C.nX ≤ 2) :
    Perfect C.toGame ∨ C.coValue ≤ 1 - 1 / (2 * width C.nA^2 * weight C) := by
  simpa only [Fintype.card_fin] using! small_questions (budget C) hx

/-- Two or fewer Bob questions. -/
theorem questions_right (C : CGame) (hy : C.nY ≤ 2) :
    Perfect C.toGame ∨ C.coValue ≤ 1 - 1 / (2 * width C.nB^2 * weight C) := by
  rcases small_questions (budget C).swap hy with h | h
  · exact .inl h.unswap
  · rw [Fintype.card_fin] at h
    exact .inr ((swap_co_le C.toGame).trans h)

theorem perfect_of_gap (C : CGame) {K : ℝ} (hk : 1 ≤ K) (hc : C.coValue = 1)
    (h : Perfect C.toGame ∨ C.coValue ≤ 1 - 1 / (K * weight C)) :
    Perfect C.toGame := by
  rcases h with h | h
  · exact h
  · rw [hc] at h
    have hp := mul_pos (zero_lt_one.trans_le hk) (budget C).pos
    exact (not_lt_of_ge h (sub_lt_self _ (one_div_pos.mpr hp))).elim

/-- A binary game with commuting value one has an actual deterministic winner. -/
theorem binary_perfect (C : CGame) (ha : C.nA ≤ 2) (hb : C.nB ≤ 2)
    (hc : C.coValue = 1) : Perfect C.toGame :=
  perfect_of_gap C (count_mul (Fin C.nX) (Fin C.nY)) hc (binary_gap C ha hb)

/-- Commuting perfection for binary outputs implies classical and finite-dimensional
perfection, even with different question sets. -/
theorem binary (C : CGame) (ha : C.nA ≤ 2) (hb : C.nB ≤ 2) (hc : C.coValue = 1) :
    C.cValue = 1 ∧ C.qValue = 1 :=
  ⟨(binary_perfect C ha hb hc).values.1, (binary_perfect C ha hb hc).values.2.1⟩

/-- Every commuting-perfect separation requires at least three questions
on each side, at least two answers on each, and at least three answers on one. -/
theorem necessary (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    3 ≤ C.nX ∧ 3 ≤ C.nY ∧ 2 ≤ C.nA ∧ 2 ≤ C.nB ∧ (3 ≤ C.nA ∨ 3 ≤ C.nB) := by
  have hn : ¬ Perfect C.toGame := fun h => hq.ne h.values.2.1
  have hx : ¬ C.nX ≤ 2 := fun h =>
    hn (perfect_of_gap C (pair_multiplier _) hc (questions_left C h))
  have hy : ¬ C.nY ≤ 2 := fun h =>
    hn (perfect_of_gap C (pair_multiplier _) hc (questions_right C h))
  have hs : ¬ (C.nX ≤ 1 ∨ C.nY ≤ 1 ∨ C.nA ≤ 1 ∨ C.nB ≤ 1) :=
    fun h => hq.ne ((singleton C h).2.trans hc)
  have hb : ¬ (C.nA ≤ 2 ∧ C.nB ≤ 2) := fun h => hn (binary_perfect C h.1 h.2 hc)
  omega

#print axioms binary_gap
#print axioms questions_left
#print axioms questions_right
#print axioms binary_perfect
#print axioms binary
#print axioms necessary

end
end MIPStar.Connes.Binary
