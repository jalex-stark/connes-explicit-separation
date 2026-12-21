import Connes.LowerBd.FiveExperiment
import Connes.LowerBd.FiveDilation
import Connes.LowerBd.Ternary

/-!
# Five binary questions force equality or a commuting gap

Uniform estimates in an arbitrary Hilbert space also control the supremum.
There is no restriction on the other player's number of questions or answers.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {W : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Five

variable {D : Type*} [Fintype D] {F : Y → Row D H} {L : ℝ}
variable (P : J → Ledger F L (Fin 2))

theorem budget (u : H) (s : Signs) (y : Y) (i : D → J)
    (h : ∀ d, (P (i d)).fails u (s (i d)) y d) :
    ∑ d, 4 * sq ((P (i d)).row.op (s (i d)) * (F y).op d) u ≤ 20 * L := by
  calc
    _ ≤ ∑ d, 4 * ∑ j, (P j).cost (s j) y d := by
      apply sum_le_sum
      intro d _
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (h d).trans
      exact single_le_sum (fun j _ => (P j).nn (s j) y d) (mem_univ (i d))
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      have he := sum_le_sum (s := univ) fun j _ => (P j).reply_cost (s j) y
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he
      linarith only [he]

/-- The dilation turns a failed Boolean assignment into one conditional moment. -/
theorem five_cost (u : H) (hu : sq 1 u = 1)
    (h : ∀ s : Signs, ∃ y, ∀ d, ∃ i : J, (P i).fails u (s i) y d) :
    1 ≤ 200000000000 * L := by
  choose y hy using h
  choose i hi using hy
  let Q := fun j => (P j).row
  have e (j : J) : Good 1 (family Q j) :=
    signed_good ((Q j).effect 0) positive_one (Commute.one_right _)
  have g (s : Signs) (d : D) (j : J) : Good ((F (y s)).op d) (family Q j) :=
    signed_good ((Q j).effect 0) ((F (y s)).pos d) ((P j).comm 0 (y s) d)
  have hl : 0 ≤ L := (sum_nonneg fun a _ => sum_nonneg fun t _ => sum_nonneg fun d _ =>
    (P 0).nn a t d).trans (P 0).bound
  refine Experiment.cost (V := Space H) (D := D) hl {
    X := letters (family Q)
    sub := reflect_sub (family Q)
    u := start u
    base := extended (family Q) positive_one e
    unit := by rw [extended_start]; exact hu
    form := fun s d => extended (family Q) ((F (y s)).pos d) (g s d)
    total := fun s => extended_total _ (F (y s)) (g s) e
    good := fun s d => extended_symm _ _ _
    pick := i
    budget := ?_ }
  intro s
  refine le_trans (le_of_eq (sum_congr rfl fun d _ => ?_))
    (budget P u s (y s) (i s) (hi s))
  exact start_cost Q _ (fun j a => (P j).comm a (y s) d) (g s d) s (i s d) u

end Five

theorem five_loss {x : Fin 5 → X} (l : ∀ i, Labels G (x i) (Fin 2))
    (hx : Function.Surjective x) (hw : Scale G W) (ht : G.total ≠ 0)
    (hn : ¬ Winner G) (S : CoStrategy X Y A B H) :
    1 ≤ 200000000000 * W * (1 - G.winProb S.corr) := by
  rw [mul_assoc]
  apply Five.five_cost (fun j => account S (l j) hw) S.ψ (unit_sq S)
  intro s
  obtain ⟨y, hy⟩ := blocked_list hx ht hn (fun j => (l j).pick (s j))
  refine ⟨y, fun d => ?_⟩
  obtain ⟨i, hi⟩ := hy d
  exact ⟨i, account_fails S _ hw hi⟩

/-- Five effective binary measurements have a numerical obstruction. -/
theorem five_labels {x : Fin 5 → X} (l : ∀ i, Labels G (x i) (Fin 2))
    (hx : Function.Surjective x) (hw : Scale G W) :
    Winner G ∨ G.coValue ≤ 1 - 1/(200000000000 * W) := by
  by_cases hn : Winner G
  · exact .inl hn
  right
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 200000000000) hw.one
  by_cases ht : G.total = 0
  · rw [no_weight ht]
    exact sub_nonneg.mpr (div_le_self zero_le_one hM)
  exact uniform_loss hM fun _ _ _ _ S => five_loss l hx hw ht hn S

/-- General alphabet sizes up to five questions and two answers, including empty types. -/
theorem five_gap {m n : ℕ} {G : Game (Fin m) Y (Fin n) B}
    (hw : Scale G W) (hm : m ≤ 5) (hn : n ≤ 2) :
    Winner G ∨ G.coValue ≤ 1 - 1/(200000000000 * W) := by
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 200000000000) hw.one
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
  exact five_labels (fun i => pad (Nat.pos_of_ne_zero hn0) hn (x i)) hx hw

/-- Main exclusion for binary answers, with completely unrestricted opposite side. -/
theorem five_winner (C : CGame) (hc : C.coValue = 1)
    (h : (C.nX ≤ 5 ∧ C.nA ≤ 2) ∨ (C.nY ≤ 5 ∧ C.nB ≤ 2)) : Winner C.toGame := by
  have hM := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 200000000000) (game_scale C).one
  rcases h with ⟨hx, ha⟩ | ⟨hy, hb⟩
  · exact perfect_of_uniform_loss hM hc (five_gap (game_scale C) hx ha)
  · exact Winner.back (perfect_of_uniform_loss hM (flip_one (G := C.toGame) hc)
      (five_gap (game_scale C).flip hy hb))

/-- In every perfect separation the binary side needs at least six questions. -/
theorem binary_needs_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY) := by
  have hn : ¬ ((C.nX ≤ 5 ∧ C.nA ≤ 2) ∨ (C.nY ≤ 5 ∧ C.nB ≤ 2)) :=
    fun h => hq.ne (five_winner C hc h).values.2
  omega

/-- Specialized to the asymmetric answer pair. -/
theorem three_two_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 6 ≤ C.nY :=
  ⟨(small_answers_questions C hc hq ha (by omega)).1, (binary_needs_six C hc hq).2 hb⟩

end
end MIPStar.LowerBd
