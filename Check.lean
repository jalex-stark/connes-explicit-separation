module

public import Solution

@[expose] public section
open MIPStar

/-! Prints the two headline statements, their axioms, the definitions of the two game values,
and the sizes of the two games. -/

#print axioms MIPStar.Connes.three_question_separation
#print axioms MIPStar.Connes.two_questions_do_not_suffice
#print axioms MIPStar.Connes.small_answer_separation
#print axioms MIPStar.Connes.Clip57.separation
#print axioms MIPStar.Connes.Clip57.commuting
#print axioms MIPStar.Connes.Clip57.sizes
#print axioms MIPStar.Connes.Double.First.closed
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

#check (MIPStar.Connes.Clip57.game : MIPStar.CGame)
#eval (MIPStar.Connes.Clip57.game.nX, MIPStar.Connes.Clip57.game.nY, MIPStar.Connes.Clip57.game.nA, MIPStar.Connes.Clip57.game.nB)
#eval (MIPStar.Connes.Clip57.game.weights.length, (MIPStar.Connes.Clip57.game.weights.map (·.2.2)).sum, MIPStar.Connes.Clip57.game.wins.length)
#eval MIPStar.Connes.Clip57.game.weights.all (fun e => e.1 < 150 && e.2.1 < 86)
#eval MIPStar.Connes.Clip57.game.wins.all (fun e => e.1 < 150 && e.2.1 < 86 && e.2.2.1 < 3 && e.2.2.2 < 2)

#check (MIPStar.Connes.Double.First.small : MIPStar.CGame)
#eval (MIPStar.Connes.Double.First.small.nX, MIPStar.Connes.Double.First.small.nY, MIPStar.Connes.Double.First.small.nA, MIPStar.Connes.Double.First.small.nB)
#eval (MIPStar.Connes.Double.First.small.weights.length, (MIPStar.Connes.Double.First.small.weights.map (·.2.2)).sum, MIPStar.Connes.Double.First.small.wins.length)
#eval MIPStar.Connes.Double.First.small.weights
