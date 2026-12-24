import Connes.LowerBd.Bits
import LeanMipstar.NPA.Correlations

/-!
# Attainment at commuting value one

`Game.coValue_attained` says that some commuting-operator strategy attains the commuting value
of any finite game with nonempty answer sets. A game of commuting value one has nonempty answer
sets, so it has a strategy that wins with probability exactly one.
-/

namespace MIPStar.Connes.Attain

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If a game with finite question and answer sets has commuting value one, then some
commuting-operator strategy on a Hilbert space wins it with probability exactly one. -/
theorem perfect_realization {G : Game X Y A B} (hc : G.coValue = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (S : CoStrategy X Y A B H), G.winProb S.corr = 1 := by
  obtain ⟨_, _, _, _⟩ := LowerBd.inhabited_of_perfect hc
  simpa only [hc] using G.coValue_attained

/-- `perfect_realization` for a finite description of a game. -/
theorem perfect_realization_cgame (C : CGame) (hc : C.coValue = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
      C.toGame.winProb S.corr = 1 :=
  perfect_realization hc

end MIPStar.Connes.Attain
