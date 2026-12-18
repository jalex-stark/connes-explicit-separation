import scratch.connes.Clip57
open MIPStar
#print axioms MIPStar.Connes.Clip57.separation
#print axioms MIPStar.Connes.Clip57.commuting
set_option pp.fullNames true in
#check @MIPStar.Connes.Clip57.separation
#print MIPStar.CGame.qValue
#print MIPStar.CGame.coValue
#print MIPStar.Game.qValue
#print MIPStar.Game.coValue
#check (MIPStar.Connes.Clip57.game : MIPStar.CGame)
#eval (MIPStar.Connes.Clip57.game.nX, MIPStar.Connes.Clip57.game.nY, MIPStar.Connes.Clip57.game.nA, MIPStar.Connes.Clip57.game.nB)
#eval (MIPStar.Connes.Clip57.game.weights.length, (MIPStar.Connes.Clip57.game.weights.map (·.2.2)).sum, MIPStar.Connes.Clip57.game.wins.length)
#eval MIPStar.Connes.Clip57.game.weights.all (fun e => e.1 < 150 && e.2.1 < 86)
#eval MIPStar.Connes.Clip57.game.wins.all (fun e => e.1 < 150 && e.2.1 < 86 && e.2.2.1 < 3 && e.2.2.2 < 2)
#eval (MIPStar.Connes.Clip57.game.weights.take 5, MIPStar.Connes.Clip57.game.wins.take 8)
