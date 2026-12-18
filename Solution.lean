module

public import Connes.Clip57
public import Connes.DoubleGames

public section

/-!
# Proofs of the three statements

The two witnesses are finite descriptions built by the proof library. The proof of the
first statement also checks the question weights directly, one for every pair.
-/

namespace MIPStar.Connes

/-- The three-question game has nine equally weighted question pairs. Commuting strategies
win with value one, while finite-dimensional tensor-product strategies lose at least
`2⁻⁵⁹⁰` in value. The witness is `Double.First.small`. -/
theorem three_question_separation :
    ∃ G : CGame, G.IsValid ∧ G.nX = 3 ∧ G.nY = 3 ∧ G.nA = 61 ∧ G.nB = 58 ∧
      (∀ x y, G.toGame.w x y = 1) ∧ G.coValue = 1 ∧ G.qValue ≤ 1 - (1 / 2 : ℝ)^590 := by
  obtain ⟨valid, x, y, a, b, _, co, q, _, _⟩ := Double.First.closed
  exact ⟨Double.First.small, valid, x, y, a, b,
    Double.weight Double.First.w Double.First.p Weft.Equal.board 61 58, co, q⟩

/-- For every game with commuting value one and strictly smaller finite-dimensional value,
each player must receive at least three possible questions. -/
theorem two_questions_do_not_suffice :
    ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → 3 ≤ D.nX ∧ 3 ≤ D.nY := by
  intro D hc hq
  obtain ⟨x, y, _⟩ := Binary.necessary D hc hq
  exact ⟨x, y⟩

/-- A second perfect commuting separation has only three and two possible answers
and a finite-dimensional loss of at least `2⁻¹²³⁵`. The witness is `Clip57.game`. -/
theorem small_answer_separation :
    ∃ G : CGame, G.IsValid ∧ G.nX = 150 ∧ G.nY = 86 ∧ G.nA = 3 ∧ G.nB = 2 ∧
      G.coValue = 1 ∧ G.qValue ≤ 1 - (1 / 2 : ℝ)^1235 := by
  obtain ⟨x, y, a, b, _⟩ := Clip57.sizes
  obtain ⟨co, q, _⟩ := Clip57.separation
  refine ⟨Clip57.game, ?_, x, y, a, b, co, q⟩
  by_contra invalid
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid invalid).symm.trans co)

end MIPStar.Connes
