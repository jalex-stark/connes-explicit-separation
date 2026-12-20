import Connes.LowerBd.Ternary
import Connes.LowerBd.FourBound

/-!
# Four binary questions on either side of a CGame
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {W : ℝ}

/-- Some question defeats all candidate answers in a proposed list if no winner exists. -/
theorem blocked_list {I : Type*} {x : I → X} (hx : Function.Surjective x)
    (ht : G.total ≠ 0) (hn : ¬ Winner G) (a : I → A) :
    ∃ y, ∀ b, ∃ i, Bad G (x i) y (a i) b := by
  by_contra! h
  choose g hg using h
  have e : ∀ t, ∃ a, ∀ y, ¬ Bad G t y a (g y) := by
    intro t
    obtain ⟨i, rfl⟩ := hx t
    exact ⟨a i, fun y => hg y i⟩
  choose f hf using e
  exact hn (winner_of_safe ht f g hf)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {D : Type*} [Fintype D] {F : Y → Row D H} {L : ℝ}

theorem Ledger.reply_cost (P : Ledger F L A) (a : A) (y : Y) :
    ∑ d, P.cost a y d ≤ L := by
  apply (P.one_question a y).trans
  apply le_trans _ P.debit_le
  exact single_le_sum (fun a _ => sum_nonneg fun y _ => sum_nonneg fun d _ =>
    P.nn a y d) (mem_univ a)

theorem budget_four (P : Fin 4 → Ledger F L (Fin 2)) (u : H) (s : Four.Signs) (y : Y)
    (i : D → Fin 4) (h : ∀ d, (P (i d)).fails u (s (i d)) y d) :
    ∑ d, sq ((F y).op d) (u + Four.obs (fun j => (P j).row) s (i d) u) ≤ 16 * L := by
  calc
    _ ≤ ∑ d, 4 * ∑ j, (P j).cost (s j) y d := by
      apply sum_le_sum
      intro d _
      apply (signed_failure ((P (i d)).row.effect _) ((F y).pos d)
        ((P (i d)).comm _ y d) u).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (h d).trans
      exact single_le_sum (fun j _ => (P j).nn (s j) y d) (mem_univ (i d))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have he := sum_le_sum (s := univ) fun j _ => (P j).reply_cost (s j) y
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
      linarith only [he]

theorem four_loss {x : Fin 4 → X} (l : ∀ i, Labels G (x i) (Fin 2))
    (hx : Function.Surjective x) (hw : Scale G W) (ht : G.total ≠ 0)
    (hn : ¬ Winner G) (S : CoStrategy X Y A B H) :
    1 ≤ 1849984 * W * (1 - G.winProb S.corr) := by
  let P := fun j => account S (l j) hw
  rw [mul_assoc]
  apply Four.four_cost (A := fun j => (P j).row) (F := bob S) _ (unit_sq S)
  intro s
  obtain ⟨y, hy⟩ := blocked_list hx ht hn (fun j => (l j).pick (s j))
  choose i hi using hy
  refine ⟨y, i, ?_, budget_four P S.ψ s y i (fun d => account_fails S _ hw (hi d))⟩
  intro d
  refine ⟨(bob S y).pos d, fun e j => ?_⟩
  exact signed_good ((P j).row.effect _) ((bob S y).pos d) ((P j).comm _ y d)

/-- Four effective binary measurements have a numerical obstruction. -/
theorem four_labels {x : Fin 4 → X} (l : ∀ i, Labels G (x i) (Fin 2))
    (hx : Function.Surjective x) (hw : Scale G W) :
    Winner G ∨ G.coValue ≤ 1 - 1/(1849984 * W) := by
  by_cases hn : Winner G
  · exact .inl hn
  right
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 1849984) hw.one
  by_cases ht : G.total = 0
  · rw [no_weight ht]
    exact sub_nonneg.mpr (div_le_self zero_le_one hM)
  exact uniform_loss hM fun _ _ _ _ S => four_loss l hx hw ht hn S

/-- Cover a possibly shorter alphabet by a list of k questions. -/
theorem cover_fin {n k : ℕ} (hp : 0 < n) (hn : n ≤ k) :
    ∃ f : Fin k → Fin n, Function.Surjective f := by
  refine ⟨fun i => ⟨min i.val (n-1), by omega⟩, fun j => ⟨⟨j.val, by omega⟩, ?_⟩⟩
  simp only [Fin.ext_iff]
  omega

/-- Pad an answer alphabet with zero effects. -/
def pad {n k : ℕ} {G : Game X Y (Fin n) B} (hp : 0 < n) (hn : n ≤ k) (x : X) :
    Labels G x (Fin k) where
  key a := ⟨a.val, by omega⟩
  pick b := ⟨min b.val (n-1), by omega⟩
  safe a y b h := by
    have he : (⟨min a.val (n-1), by omega⟩ : Fin n) = a := by
      simp only [Fin.ext_iff]
      omega
    rwa [he] at h

/-- General alphabet sizes up to four questions and two answers, including empty types. -/
theorem four_gap {m n : ℕ} {G : Game (Fin m) Y (Fin n) B}
    (hw : Scale G W) (hm : m ≤ 4) (hn : n ≤ 2) :
    Winner G ∨ G.coValue ≤ 1 - 1/(1849984 * W) := by
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 1849984) hw.one
  by_cases hm0 : m = 0
  · subst m
    right
    rw [no_weight (show G.total = 0 by simp [Game.total])]
    exact sub_nonneg.mpr (div_le_self zero_le_one hM)
  by_cases hn0 : n = 0
  · subst n
    right
    refine G.coValue_le (sub_nonneg.mpr (div_le_self zero_le_one hM)) ?_
    intro H _ _ _ S
    have h := S.alice_sum ⟨0, Nat.pos_of_ne_zero hm0⟩
    have e := congrArg (fun T : H →L[ℂ] H => T S.ψ) h
    simp only [Finset.univ_eq_empty, sum_empty, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.one_apply] at e
    have hψ := S.norm_ψ
    rw [← e, norm_zero] at hψ
    exact (zero_ne_one hψ).elim
  obtain ⟨x, hx⟩ := cover_fin (Nat.pos_of_ne_zero hm0) hm
  exact four_labels (fun i => pad (Nat.pos_of_ne_zero hn0) hn (x i)) hx hw

/-- Main exclusion for binary answers, with completely unrestricted opposite side. -/
theorem four_winner (C : CGame) (hc : C.coValue = 1)
    (h : (C.nX ≤ 4 ∧ C.nA ≤ 2) ∨ (C.nY ≤ 4 ∧ C.nB ≤ 2)) : Winner C.toGame := by
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 1849984) (game_scale C).one
  rcases h with ⟨hx, ha⟩ | ⟨hy, hb⟩
  · exact perfect_of_uniform_loss hM hc (four_gap (game_scale C) hx ha)
  · exact Winner.back (perfect_of_uniform_loss hM (flip_one (G := C.toGame) hc)
      (four_gap (game_scale C).flip hy hb))

/-- In every perfect separation the binary side needs at least five questions. -/
theorem binary_needs_five (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 5 ≤ C.nX) ∧ (C.nB ≤ 2 → 5 ≤ C.nY) := by
  have hn : ¬ ((C.nX ≤ 4 ∧ C.nA ≤ 2) ∨ (C.nY ≤ 4 ∧ C.nB ≤ 2)) :=
    fun h => hq.ne (four_winner C hc h).values.2
  omega

/-- Specialized to the asymmetric answer pair. -/
theorem three_two (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 5 ≤ C.nY :=
  ⟨(small_answers_questions C hc hq ha (by omega)).1, (binary_needs_five C hc hq).2 hb⟩

end
end MIPStar.LowerBd
