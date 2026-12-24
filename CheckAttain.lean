import Connes.Attain.Headlines

/-!
Attainment of commuting value one: the general theorem and the headline games.
The statements are repeated in full, then the axioms are printed.
-/
set_option pp.fullNames true

open MIPStar

example {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (hc : G.coValue = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (S : CoStrategy X Y A B H), G.winProb S.corr = 1 :=
  Connes.Attain.perfect_realization hc

example (C : CGame) (hc : C.coValue = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
      C.toGame.winProb S.corr = 1 :=
  Connes.Attain.perfect_realization_cgame C hc

/-- Game D, with 3 questions to each player, 61 answers for one and 58 for the other. -/
example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin 3) (Fin 3) (Fin 61) (Fin 58) H),
      Connes.Double.First.small.toGame.winProb S.corr = 1 :=
  Connes.Attain.small_attained

/-- Game C, with 150 and 86 questions and 3 and 2 answers. -/
example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin 150) (Fin 86) (Fin 3) (Fin 2) H),
      Connes.Clip57.game.toGame.winProb S.corr = 1 :=
  Connes.Attain.clip57_attained

example :
    let C := GapFormal.questions31Game
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
      C.toGame.winProb S.corr = 1 :=
  Connes.Attain.questions31_attained

example :
    let C := GapFormal.scalePriceGame
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
      C.toGame.winProb S.corr = 1 :=
  Connes.Attain.scalePrice_attained

example : ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
    C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
    Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB ≤ 4531056 ∧
    (Nat.clog 2 C.nX + 7) / 8 + (Nat.clog 2 C.nY + 7) / 8 +
      (Nat.clog 2 C.nA + 7) / 8 + (Nat.clog 2 C.nB + 7) / 8 ≤ 566382 ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : CoStrategy (Fin C.nX) (Fin C.nY) (Fin C.nA) (Fin C.nB) H),
      C.toGame.winProb S.corr = 1 :=
  Connes.Attain.half_gap_bytes_attained

#check @MIPStar.Connes.Attain.perfect_realization
#check @MIPStar.Connes.Attain.perfect_realization_cgame
#check @MIPStar.Connes.Attain.small_attained
#check @MIPStar.Connes.Attain.clip57_attained
#check @MIPStar.Connes.Attain.questions31_attained
#check @MIPStar.Connes.Attain.scalePrice_attained
#check @MIPStar.Connes.Attain.half_gap_bytes_attained
#print MIPStar.CoStrategy
#print MIPStar.CoStrategy.corr
#print MIPStar.Game.winProb

#print axioms MIPStar.Connes.Attain.perfect_realization
#print axioms MIPStar.Connes.Attain.perfect_realization_cgame
#print axioms MIPStar.Connes.Attain.small_attained
#print axioms MIPStar.Connes.Attain.clip57_attained
#print axioms MIPStar.Connes.Attain.questions31_attained
#print axioms MIPStar.Connes.Attain.scalePrice_attained
#print axioms MIPStar.Connes.Attain.half_gap_bytes_attained
