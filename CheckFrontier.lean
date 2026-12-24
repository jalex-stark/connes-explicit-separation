import Connes.Phase3Gap.Fjord

/-! Statements, axioms and table comparisons for the `Phase3Gap.Fjord` bounds on the main game
and the seven Appendix B tables, and for the two small-answer games `nacre` and
`silicaBalanced`. The other Fjord games are in `Deprecated/CheckFrontierAll.lean`. -/
open MIPStar.Connes

#print axioms MIPStar.Connes.Phase3Gap.Fjord.paper
#print axioms MIPStar.Connes.Phase3Gap.Fjord.trade
#print axioms MIPStar.Connes.Phase3Gap.Fjord.ten
#print axioms MIPStar.Connes.Phase3Gap.Fjord.eleven
#print axioms MIPStar.Connes.Phase3Gap.Fjord.thirteen
#print axioms MIPStar.Connes.Phase3Gap.Fjord.fourteen
#print axioms MIPStar.Connes.Phase3Gap.Fjord.seventeen
#print axioms MIPStar.Connes.Phase3Gap.Fjord.wing
#print axioms MIPStar.Connes.Phase3Gap.Fjord.nacre
#print axioms MIPStar.Connes.Phase3Gap.Fjord.silicaBalanced

set_option pp.fullNames true
#check @MIPStar.Connes.Phase3Gap.Fjord.paper
#check @MIPStar.Connes.Phase3Gap.Fjord.trade
#check @MIPStar.Connes.Phase3Gap.Fjord.ten
#check @MIPStar.Connes.Phase3Gap.Fjord.eleven
#check @MIPStar.Connes.Phase3Gap.Fjord.thirteen
#check @MIPStar.Connes.Phase3Gap.Fjord.fourteen
#check @MIPStar.Connes.Phase3Gap.Fjord.seventeen
#check @MIPStar.Connes.Phase3Gap.Fjord.wing
#check @MIPStar.Connes.Phase3Gap.Fjord.nacre
#check @MIPStar.Connes.Phase3Gap.Fjord.silicaBalanced

#print MIPStar.Connes.Duo.Result
#print MIPStar.Connes.Tradeoff.Single.Result
#print MIPStar.Connes.Tradeoff.SingleRect.Result
#print MIPStar.Connes.Phase3Wing.Harp.Result
#print MIPStar.Connes.Phase3Gap.FlintBinary.Result

/-- Executable comparison. The Lean proofs have no file input. -/
private def verify (file name : String) (g : MIPStar.CGame) : IO Unit := do
  let header := s!"G {name} {g.nX} {g.nY} {g.nA} {g.nB}"
  let weights := g.weights.map fun (x,y,w) => s!"W {x} {y} {w}"
  let wins := g.wins.map fun (x,y,a,b) => s!"V {x} {y} {a} {b}"
  let actual := String.intercalate "\n" (header :: (weights ++ wins)) ++ "\n"
  unless actual.toUTF8 == (← IO.FS.readBinFile s!"data/frontier/{file}.txt") do
    throw (IO.userError s!"Table mismatch for {file}")
  IO.println s!"Matched {file}.txt, {header}, {weights.length} weights and {wins.length} wins."

#eval verify "First" "First" Double.First.small
#eval verify "Shard55" "Shard55" Tradeoff.Shard55.small
#eval verify "Single10" "Single10" Tradeoff.Single10.game
#eval verify "Single11" "Single11" Tradeoff.Single11.game
#eval verify "Single13x8" "Single13x8" Tradeoff.Single13x8.game
#eval verify "Single14x8" "Single14x8" Tradeoff.Single14x8.game
#eval verify "Single17x12" "Single17x12" Tradeoff.Single17x12.game
#eval verify "SingleWing" "SingleWing" Tradeoff.SingleWing.game
#eval verify "Nacre" "nacre" Phase3Wing.Nacre.game
#eval verify "SilicaBalanced" "silicabalanced" Phase3Wing.Silica.balanced
