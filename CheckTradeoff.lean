import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleWing

/-!
# Appendix B

The imported statements live in the library. This file reports their types,
axioms and evaluated tables without adding assumptions to them.
-/

open MIPStar MIPStar.Connes MIPStar.Connes.Tradeoff

#print Duo.Result
#print Single.Result
#print SingleRect.Result
#print Crown.tiny
#check @Skew.no
#print axioms Skew.no

#check @Shard55.closed
#print axioms Shard55.closed
#check @Single10.closed
#print axioms Single10.closed
#check @Single11.closed
#print axioms Single11.closed
#check @Single13x8.closed
#print axioms Single13x8.closed
#check @Single14x8.closed
#print axioms Single14x8.closed
#check @Single17x12.closed
#print axioms Single17x12.closed
#check @SingleWing.closed
#print axioms SingleWing.closed

/-- Dimensions, number of weights, sum of weights, number of wins, bounds and unit weights. -/
private def report (g : CGame) :=
  ((g.nX, g.nY, g.nA, g.nB), g.weights.length, (g.weights.map (·.2.2)).sum, g.wins.length,
   g.weights.all (fun (x,y,w) => x < g.nX && y < g.nY && w == 1) &&
   g.wins.all (fun (x,y,a,b) => x < g.nX && y < g.nY && a < g.nA && b < g.nB))

#eval report Shard55.small
#eval report Single10.game
#eval report Single11.game
#eval report Single13x8.game
#eval report Single14x8.game
#eval report Single17x12.game
#eval report SingleWing.game
