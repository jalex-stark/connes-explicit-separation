module

public import Solution
public meta import Connes.Clip57
public meta import Connes.DoubleGames

@[expose] public section
open MIPStar

/-! Prints the three comparator targets and their dependencies. Also inspects both
witnesses and compares the main game with its supplied table. -/

set_option pp.fullNames true in
#check @MIPStar.Connes.three_question_separation
set_option pp.fullNames true in
#check @MIPStar.Connes.two_questions_do_not_suffice
set_option pp.fullNames true in
#check @MIPStar.Connes.small_answer_separation

#print axioms MIPStar.Connes.three_question_separation
#print axioms MIPStar.Connes.two_questions_do_not_suffice
#print axioms MIPStar.Connes.small_answer_separation
#print axioms MIPStar.Connes.Clip57.separation
#print axioms MIPStar.Connes.Clip57.commuting
#print axioms MIPStar.Connes.Clip57.sizes
#print axioms MIPStar.Connes.Double.First.closed
#print axioms MIPStar.Connes.Double.First.uniform
#print axioms MIPStar.Connes.Hinge.Flux.no
#print axioms MIPStar.Connes.Binary.necessary

set_option pp.fullNames true in
#check @MIPStar.Connes.Clip57.separation
set_option pp.fullNames true in
#check @MIPStar.Connes.Double.First.closed
#print MIPStar.Connes.Duo.Result
#print MIPStar.CGame.IsValid
#print MIPStar.CGame.qValue
#print MIPStar.CGame.coValue
#print MIPStar.Game.qValue
#print MIPStar.Game.coValue

private def sizes (g : CGame) := (g.nX, g.nY, g.nA, g.nB)

private def counts (g : CGame) :=
  (g.weights.length, (g.weights.map (·.2.2)).sum, g.wins.length)

private def inRange (g : CGame) : Bool :=
  g.weights.all (fun (x,y,_) => x < g.nX && y < g.nY) &&
  g.wins.all (fun (x,y,a,b) => x < g.nX && y < g.nY && a < g.nA && b < g.nB)

#check (MIPStar.Connes.Clip57.game : MIPStar.CGame)
#eval sizes Connes.Clip57.game
#eval counts Connes.Clip57.game
#eval inRange Connes.Clip57.game

#check (MIPStar.Connes.Double.First.small : MIPStar.CGame)
#eval sizes Connes.Double.First.small
#eval counts Connes.Double.First.small
#eval inRange Connes.Double.First.small
#eval Connes.Double.First.small.weights

/-- An executable comparison only. The proof does not read any data file. -/
private def verifyTable (g : CGame) : IO Unit := do
  let head := s!"G double {g.nX} {g.nY} {g.nA} {g.nB}"
  let weights := g.weights.map fun (x,y,w) => s!"W {x} {y} {w}"
  let wins := g.wins.map fun (x,y,a,b) => s!"V {x} {y} {a} {b}"
  let actual := String.intercalate "\n" (head :: (weights ++ wins)) ++ "\n"
  unless actual.toUTF8 == (← IO.FS.readBinFile "data/double_table.txt") do
    throw (IO.userError "Game D differs from data/double_table.txt")
  IO.println "Game D matches data/double_table.txt byte for byte."

#eval verifyTable Connes.Double.First.small
