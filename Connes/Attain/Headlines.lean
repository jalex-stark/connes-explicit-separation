import Connes.Attain.Perfect
import Connes.Clip57
import Connes.DoubleGames
import Connes.GapFormal.NamedQuestions
import Connes.GapFormal.NamedScalePrice
import Connes.HalfGap.Main

/-!
# Perfect commuting-operator strategies for the headline games

Each of these games has commuting value one, so by `perfect_realization_cgame` some
commuting-operator strategy wins it with probability exactly one.
-/

namespace MIPStar.Connes.Attain

/-- Some commuting-operator strategy wins the game D, with three questions to each player,
with probability exactly one. -/
theorem small_attained :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin Double.First.small.nX) (Fin Double.First.small.nY)
        (Fin Double.First.small.nA) (Fin Double.First.small.nB) H),
      Double.First.small.toGame.winProb S.corr = 1 :=
  perfect_realization_cgame Double.First.small Double.First.wins

/-- Some commuting-operator strategy wins the game C, with three answers against two,
with probability exactly one. -/
theorem clip57_attained :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin Clip57.game.nX) (Fin Clip57.game.nY)
        (Fin Clip57.game.nA) (Fin Clip57.game.nB) H),
      Clip57.game.toGame.winProb S.corr = 1 :=
  perfect_realization_cgame Clip57.game Clip57.commuting

/-- Some commuting-operator strategy wins the uniform game with 31-bit questions with
probability exactly one. -/
theorem questions31_attained :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin GapFormal.questions31Game.nX) (Fin GapFormal.questions31Game.nY)
        (Fin GapFormal.questions31Game.nA) (Fin GapFormal.questions31Game.nB) H),
      GapFormal.questions31Game.toGame.winProb S.corr = 1 :=
  perfect_realization_cgame GapFormal.questions31Game GapFormal.questions31Game_spec.2.2.2.1

/-- Some commuting-operator strategy wins the Scale Price game with probability exactly one. -/
theorem scalePrice_attained :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin GapFormal.scalePriceGame.nX) (Fin GapFormal.scalePriceGame.nY)
        (Fin GapFormal.scalePriceGame.nA) (Fin GapFormal.scalePriceGame.nB) H),
      GapFormal.scalePriceGame.toGame.winProb S.corr = 1 :=
  perfect_realization_cgame GapFormal.scalePriceGame GapFormal.scalePriceGame_spec.1

/-- The half-gap game of `half_gap_bytes`, with messages of at most 566,382 bytes in total and
finite-dimensional value below 0.499999, together with a commuting-operator strategy that wins
it with probability exactly one. -/
theorem half_gap_bytes_attained :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      GapFormal.messageBits C ≤ 4531056 ∧ GapFormal.messageBytes C ≤ 566382 ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
        C.toGame.winProb S.corr = 1 := by
  obtain ⟨C, hc, hq, hh, hx, hy, ha, hb, hm, hn⟩ := GapFormal.HalfGap.half_gap_bytes
  exact ⟨C, hc, hq, hh, hx, hy, ha, hb, hm, hn, perfect_realization_cgame C hc⟩

end MIPStar.Connes.Attain
