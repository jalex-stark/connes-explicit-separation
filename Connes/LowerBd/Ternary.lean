import Connes.LowerBd.Rows

/-!
# Ternary lower bounds for the trusted CGame type
-/

namespace MIPStar.LowerBd
noncomputable section

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {W : ℝ}

/-- A nonzero score needs all four alphabets, including at a supremum. -/
theorem inhabited_of_perfect (h : G.coValue = 1) :
    Nonempty X ∧ Nonempty Y ∧ Nonempty A ∧ Nonempty B := by
  have ht := positive_total h
  have hx : Nonempty X := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    exact ht (by simp [Game.total])
  have hy : Nonempty Y := by
    by_contra he
    haveI := not_nonempty_iff.mp he
    exact ht (by simp [Game.total])
  refine ⟨hx, hy, ?_⟩
  obtain ⟨x⟩ := hx
  obtain ⟨y⟩ := hy
  by_contra hn
  suffices G.coValue ≤ 0 by linarith
  apply G.coValue_le le_rfl
  intro H _ _ _ S
  have hp := S.corr_isProb.sum_eq_one x y
  rcases not_and_or.mp hn with ha | hb
  · haveI := not_nonempty_iff.mp ha
    simp at hp
  · haveI := not_nonempty_iff.mp hb
    simp at hp

/-- An elementary covering of a nonempty initial segment by three indices. -/
theorem cover_three {m : ℕ} (hm : 1 ≤ m) (he : m ≤ 3) :
    ∃ x z t : Fin m, ThreeRows x z t := by
  refine ⟨⟨0, hm⟩, ⟨min 1 (m-1), by omega⟩, ⟨min 2 (m-1), by omega⟩, ?_⟩
  intro i
  simp only [Fin.ext_iff]
  omega

theorem uniform_three_loss {x z t : X} (hw : Scale G W) (ht : G.total ≠ 0)
    (hn : ¬ Winner G) (hx : ThreeRows x z t) (ha : Fintype.card A ≤ 3)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) :
    1 ≤ 924 * (Fintype.card A : ℝ)^2 * W * (1 - G.winProb S.corr) := by
  have ho := account_obstruction S (literal G x) (literal G z) (literal G t) hw ht hn hx
  have h := (cover_lower _ _ _ (K := 66) (s := 2) (by norm_num) (by norm_num)
    S.ψ ho).trans (ternary_deficit _ _ _ (unit_sq S) ha ha)
  linarith only [h]

/-- Quantitative three-row exclusion, before specializing the weights to naturals. -/
theorem uniform_three {x z t : X} (hw : Scale G W) (hx : ThreeRows x z t)
    (ha : Fintype.card A ≤ 3) :
    Winner G ∨ G.coValue ≤ 1 - 1/(924 * (max 1 (Fintype.card A : ℝ))^2 * W) := by
  by_cases hn : Winner G
  · exact .inl hn
  right
  have hM := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 924)
      (show 1 ≤ (max 1 (Fintype.card A : ℝ))^2 from one_le_pow₀ (le_max_left _ _))) hw.one
  by_cases ht : G.total = 0
  · rw [no_weight ht]
    exact sub_nonneg.mpr (div_le_self zero_le_one hM)
  apply uniform_loss hM
  intro H _ _ _ S
  apply (uniform_three_loss hw ht hn hx ha S).trans
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (G.winProb_le_one S.corr_isProb))
  apply mul_le_mul_of_nonneg_right _ hw.pos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _

/-- Quantitative obstruction for all three-or-fewer question and answer sides. -/
theorem ternary_gap (C : CGame) (hx : C.nX ≤ 3) (ha : C.nA ≤ 3) :
    Winner C.toGame ∨ C.coValue ≤ 1 - 1/(924 * (max 1 (C.nA : ℝ))^2 * scale C) := by
  by_cases he : C.nX = 0
  · right
    haveI : IsEmpty (Fin C.nX) := he.symm ▸ (inferInstance : IsEmpty (Fin 0))
    have ht : C.toGame.total = 0 := by simp [Game.total]
    rw [CGame.coValue, no_weight ht]
    exact sub_nonneg.mpr (div_le_self zero_le_one
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_max_left _ _)))
        (game_scale C).one))
  obtain ⟨_, _, _, h⟩ := cover_three (Nat.one_le_iff_ne_zero.mpr he) hx
  simpa only [Fintype.card_fin, CGame.coValue] using
    uniform_three (game_scale C) h (by simpa only [Fintype.card_fin] using ha)

/-- Either orientation of the small side suffices, irrespective of the other alphabets. -/
theorem ternary_winner (C : CGame) (hc : C.coValue = 1)
    (h : (C.nX ≤ 3 ∧ C.nA ≤ 3) ∨ (C.nY ≤ 3 ∧ C.nB ≤ 3)) : Winner C.toGame := by
  have e := inhabited_of_perfect (G := C.toGame) hc
  rcases h with ⟨hx, ha⟩ | ⟨hy, hb⟩
  · obtain ⟨_, _, _, ht⟩ := cover_three (Fin.pos_iff_nonempty.mpr e.1) hx
    apply perfect_of_uniform_loss _ hc
      (uniform_three (game_scale C) ht (by simpa only [Fintype.card_fin] using ha))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_max_left _ _)))
      (game_scale C).one
  · obtain ⟨_, _, _, ht⟩ := cover_three (Fin.pos_iff_nonempty.mpr e.2.1) hy
    apply Winner.back
    apply perfect_of_uniform_loss _ (flip_one (G := C.toGame) hc)
      (uniform_three (game_scale C).flip ht (by simpa only [Fintype.card_fin] using hb))
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_max_left _ _)))
      (game_scale C).one

/-- In a perfect separation, three questions on a side require at least four answers. -/
theorem three_needs_four (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB) := by
  have hn : ¬ ((C.nX ≤ 3 ∧ C.nA ≤ 3) ∨ (C.nY ≤ 3 ∧ C.nB ≤ 3)) :=
    fun h => hq.ne (ternary_winner C hc h).values.2
  omega

/-- In particular, both orientations of the 3-by-2 answer pair need four questions each. -/
theorem small_answers_questions (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 3) : 4 ≤ C.nX ∧ 4 ≤ C.nY := by
  have h := three_needs_four C hc hq
  omega

end
end MIPStar.LowerBd
