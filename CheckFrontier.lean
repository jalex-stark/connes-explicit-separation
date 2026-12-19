import Connes.Phase3Gap.Glacier

/-! Statements, axioms and optional table comparisons for the additional bounds. -/
open MIPStar.Connes

#print axioms MIPStar.Connes.Phase3Gap.Glacier.gull
#print axioms MIPStar.Connes.Phase3Gap.Glacier.wren
#print axioms MIPStar.Connes.Phase3Gap.Glacier.finch
#print axioms MIPStar.Connes.Phase3Gap.Glacier.tern
#print axioms MIPStar.Connes.Phase3Gap.Glacier.kite
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plover
#print axioms MIPStar.Connes.Phase3Gap.Glacier.murre
#print axioms MIPStar.Connes.Phase3Gap.Glacier.auk
#print axioms MIPStar.Connes.Phase3Gap.Glacier.falcon
#print axioms MIPStar.Connes.Phase3Gap.Glacier.heron
#print axioms MIPStar.Connes.Phase3Gap.Glacier.pipit
#print axioms MIPStar.Connes.Phase3Gap.Glacier.rook
#print axioms MIPStar.Connes.Phase3Gap.Glacier.paper
#print axioms MIPStar.Connes.Phase3Gap.Glacier.balanced
#print axioms MIPStar.Connes.Phase3Gap.Glacier.saber
#print axioms MIPStar.Connes.Phase3Gap.Glacier.trade
#print axioms MIPStar.Connes.Phase3Gap.Glacier.half
#print axioms MIPStar.Connes.Phase3Gap.Glacier.foil
#print axioms MIPStar.Connes.Phase3Gap.Glacier.knot
#print axioms MIPStar.Connes.Phase3Gap.Glacier.bend
#print axioms MIPStar.Connes.Phase3Gap.Glacier.cord
#print axioms MIPStar.Connes.Phase3Gap.Glacier.reed
#print axioms MIPStar.Connes.Phase3Gap.Glacier.flint
#print axioms MIPStar.Connes.Phase3Gap.Glacier.pearl
#print axioms MIPStar.Connes.Phase3Gap.Glacier.star
#print axioms MIPStar.Connes.Phase3Gap.Glacier.lark
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quill
#print axioms MIPStar.Connes.Phase3Gap.Glacier.ten
#print axioms MIPStar.Connes.Phase3Gap.Glacier.eleven
#print axioms MIPStar.Connes.Phase3Gap.Glacier.thirteen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.fourteen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.seventeen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.wing
#print axioms MIPStar.Connes.Phase3Gap.Glacier.rectangle
#print axioms MIPStar.Connes.Phase3Gap.Glacier.nest
#print axioms MIPStar.Connes.Phase3Gap.Glacier.five
#print axioms MIPStar.Connes.Phase3Gap.Glacier.four
#print axioms MIPStar.Connes.Phase3Gap.Glacier.woven
#print axioms MIPStar.Connes.Phase3Gap.Glacier.loom
#print axioms MIPStar.Connes.Phase3Gap.Glacier.bay
#print axioms MIPStar.Connes.Phase3Gap.Glacier.twill
#print axioms MIPStar.Connes.Phase3Gap.Glacier.kestrel
#print axioms MIPStar.Connes.Phase3Gap.Glacier.jet
#print axioms MIPStar.Connes.Phase3Gap.Glacier.drake
#print axioms MIPStar.Connes.Phase3Gap.Glacier.spur
#print axioms MIPStar.Connes.Phase3Gap.Glacier.merlin
#print axioms MIPStar.Connes.Phase3Gap.Glacier.cygnet
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quayfive
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quaysix
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quayseven
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quayeight
#print axioms MIPStar.Connes.Phase3Gap.Glacier.quaynine
#print axioms MIPStar.Connes.Phase3Gap.Glacier.dockeleven
#print axioms MIPStar.Connes.Phase3Gap.Glacier.docktwelve
#print axioms MIPStar.Connes.Phase3Gap.Glacier.dockfourteen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.docksixteen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.dockeighteen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.docktwentyfour
#print axioms MIPStar.Connes.Phase3Gap.Glacier.dockthirtytwo
#print axioms MIPStar.Connes.Phase3Gap.Glacier.twine
#print axioms MIPStar.Connes.Phase3Gap.Glacier.taper
#print axioms MIPStar.Connes.Phase3Gap.Glacier.harp
#print axioms MIPStar.Connes.Phase3Gap.Glacier.binaryBalanced
#print axioms MIPStar.Connes.Phase3Gap.Glacier.binaryNarrow
#print axioms MIPStar.Connes.Phase3Gap.Glacier.hex
#print axioms MIPStar.Connes.Phase3Gap.Glacier.sept
#print axioms MIPStar.Connes.Phase3Gap.Glacier.oct
#print axioms MIPStar.Connes.Phase3Gap.Glacier.braidfive
#print axioms MIPStar.Connes.Phase3Gap.Glacier.braidsix
#print axioms MIPStar.Connes.Phase3Gap.Glacier.braidseven
#print axioms MIPStar.Connes.Phase3Gap.Glacier.braidnine
#print axioms MIPStar.Connes.Phase3Gap.Glacier.pine
#print axioms MIPStar.Connes.Phase3Gap.Glacier.elm
#print axioms MIPStar.Connes.Phase3Gap.Glacier.oak
#print axioms MIPStar.Connes.Phase3Gap.Glacier.aspen
#print axioms MIPStar.Connes.Phase3Gap.Glacier.ash
#print axioms MIPStar.Connes.Phase3Gap.Glacier.maple
#print axioms MIPStar.Connes.Phase3Gap.Glacier.cedar
#print axioms MIPStar.Connes.Phase3Gap.Glacier.fir
#print axioms MIPStar.Connes.Phase3Gap.Glacier.spruce
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainFold
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainBraid
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainSaber
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainEqual
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainLeft
#print axioms MIPStar.Connes.Phase3Gap.Glacier.plainRight
#print axioms MIPStar.Connes.Phase3Small.Half.uniform
#print axioms MIPStar.Connes.Phase3Small.Foil.uniform
#print axioms MIPStar.Connes.Phase3Small.Knot.uniform
#print axioms MIPStar.Connes.Phase3Small.Bend.uniform
#print axioms MIPStar.Connes.Phase3Small.Cord.uniform
#print axioms MIPStar.Connes.Phase3Small.Reed.uniform
#print axioms MIPStar.Connes.Phase3Small.Flint.uniform
#print axioms MIPStar.Connes.Phase3Small.Pearl.uniform
#print axioms MIPStar.Connes.Phase3Small.Star.uniform
#print axioms MIPStar.Connes.Phase3Small.Lark.uniform
#print axioms MIPStar.Connes.Phase3Small.Quill.uniform
#print axioms MIPStar.Connes.Phase3Small.Gull.uniform
#print axioms MIPStar.Connes.Phase3Small.Wren.uniform
#print axioms MIPStar.Connes.Phase3Small.Finch.uniform
#print axioms MIPStar.Connes.Phase3Small.Tern.uniform
#print axioms MIPStar.Connes.Phase3Small.Kite.uniform
#print axioms MIPStar.Connes.Phase3Small.Plover.uniform
#print axioms MIPStar.Connes.Phase3Small.Murre.uniform
#print axioms MIPStar.Connes.Phase3Small.Auk.uniform
#print axioms MIPStar.Connes.Phase3Small.Falcon.uniform
#print axioms MIPStar.Connes.Phase3Small.Heron.uniform
#print axioms MIPStar.Connes.Phase3Small.Pipit.uniform
#print axioms MIPStar.Connes.Phase3Small.Rook.uniform
#print axioms MIPStar.Connes.Phase3Small.Kestrel.uniform
#print axioms MIPStar.Connes.Phase3Small.Merlin.uniform
#print axioms MIPStar.Connes.Phase3Small.Cygnet.uniform
#print axioms MIPStar.Connes.Phase3Gap.Four.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Five.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Hex.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Sept.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Oct.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Woven.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Loom.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Bay.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Jet.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Spur.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Drake.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.QuayFive.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.QuaySix.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.QuaySeven.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.QuayEight.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.QuayNine.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockEleven.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockTwelve.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockFourteen.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockSixteen.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockEighteen.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockTwentyFour.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.DockThirtyTwo.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Twill.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.BraidFive.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.BraidSix.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.BraidSeven.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.BraidNine.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Pine.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Elm.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Oak.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Aspen.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Ash.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Maple.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Cedar.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Fir.unit_weights
#print axioms MIPStar.Connes.Phase3Gap.Spruce.unit_weights
#print axioms MIPStar.Connes.Phase3Wing.Nest.unit_weights

set_option pp.fullNames true
#check @MIPStar.Connes.Phase3Gap.Glacier.gull
#check @MIPStar.Connes.Phase3Gap.Glacier.wren
#check @MIPStar.Connes.Phase3Gap.Glacier.finch
#check @MIPStar.Connes.Phase3Gap.Glacier.tern
#check @MIPStar.Connes.Phase3Gap.Glacier.kite
#check @MIPStar.Connes.Phase3Gap.Glacier.plover
#check @MIPStar.Connes.Phase3Gap.Glacier.murre
#check @MIPStar.Connes.Phase3Gap.Glacier.auk
#check @MIPStar.Connes.Phase3Gap.Glacier.falcon
#check @MIPStar.Connes.Phase3Gap.Glacier.heron
#check @MIPStar.Connes.Phase3Gap.Glacier.pipit
#check @MIPStar.Connes.Phase3Gap.Glacier.rook
#check @MIPStar.Connes.Phase3Gap.Glacier.paper
#check @MIPStar.Connes.Phase3Gap.Glacier.balanced
#check @MIPStar.Connes.Phase3Gap.Glacier.saber
#check @MIPStar.Connes.Phase3Gap.Glacier.trade
#check @MIPStar.Connes.Phase3Gap.Glacier.half
#check @MIPStar.Connes.Phase3Gap.Glacier.foil
#check @MIPStar.Connes.Phase3Gap.Glacier.knot
#check @MIPStar.Connes.Phase3Gap.Glacier.bend
#check @MIPStar.Connes.Phase3Gap.Glacier.cord
#check @MIPStar.Connes.Phase3Gap.Glacier.reed
#check @MIPStar.Connes.Phase3Gap.Glacier.flint
#check @MIPStar.Connes.Phase3Gap.Glacier.pearl
#check @MIPStar.Connes.Phase3Gap.Glacier.star
#check @MIPStar.Connes.Phase3Gap.Glacier.lark
#check @MIPStar.Connes.Phase3Gap.Glacier.quill
#check @MIPStar.Connes.Phase3Gap.Glacier.ten
#check @MIPStar.Connes.Phase3Gap.Glacier.eleven
#check @MIPStar.Connes.Phase3Gap.Glacier.thirteen
#check @MIPStar.Connes.Phase3Gap.Glacier.fourteen
#check @MIPStar.Connes.Phase3Gap.Glacier.seventeen
#check @MIPStar.Connes.Phase3Gap.Glacier.wing
#check @MIPStar.Connes.Phase3Gap.Glacier.rectangle
#check @MIPStar.Connes.Phase3Gap.Glacier.nest
#check @MIPStar.Connes.Phase3Gap.Glacier.five
#check @MIPStar.Connes.Phase3Gap.Glacier.four
#check @MIPStar.Connes.Phase3Gap.Glacier.woven
#check @MIPStar.Connes.Phase3Gap.Glacier.loom
#check @MIPStar.Connes.Phase3Gap.Glacier.bay
#check @MIPStar.Connes.Phase3Gap.Glacier.twill
#check @MIPStar.Connes.Phase3Gap.Glacier.kestrel
#check @MIPStar.Connes.Phase3Gap.Glacier.jet
#check @MIPStar.Connes.Phase3Gap.Glacier.drake
#check @MIPStar.Connes.Phase3Gap.Glacier.spur
#check @MIPStar.Connes.Phase3Gap.Glacier.merlin
#check @MIPStar.Connes.Phase3Gap.Glacier.cygnet
#check @MIPStar.Connes.Phase3Gap.Glacier.quayfive
#check @MIPStar.Connes.Phase3Gap.Glacier.quaysix
#check @MIPStar.Connes.Phase3Gap.Glacier.quayseven
#check @MIPStar.Connes.Phase3Gap.Glacier.quayeight
#check @MIPStar.Connes.Phase3Gap.Glacier.quaynine
#check @MIPStar.Connes.Phase3Gap.Glacier.dockeleven
#check @MIPStar.Connes.Phase3Gap.Glacier.docktwelve
#check @MIPStar.Connes.Phase3Gap.Glacier.dockfourteen
#check @MIPStar.Connes.Phase3Gap.Glacier.docksixteen
#check @MIPStar.Connes.Phase3Gap.Glacier.dockeighteen
#check @MIPStar.Connes.Phase3Gap.Glacier.docktwentyfour
#check @MIPStar.Connes.Phase3Gap.Glacier.dockthirtytwo
#check @MIPStar.Connes.Phase3Gap.Glacier.twine
#check @MIPStar.Connes.Phase3Gap.Glacier.taper
#check @MIPStar.Connes.Phase3Gap.Glacier.harp
#check @MIPStar.Connes.Phase3Gap.Glacier.binaryBalanced
#check @MIPStar.Connes.Phase3Gap.Glacier.binaryNarrow
#check @MIPStar.Connes.Phase3Gap.Glacier.hex
#check @MIPStar.Connes.Phase3Gap.Glacier.sept
#check @MIPStar.Connes.Phase3Gap.Glacier.oct
#check @MIPStar.Connes.Phase3Gap.Glacier.braidfive
#check @MIPStar.Connes.Phase3Gap.Glacier.braidsix
#check @MIPStar.Connes.Phase3Gap.Glacier.braidseven
#check @MIPStar.Connes.Phase3Gap.Glacier.braidnine
#check @MIPStar.Connes.Phase3Gap.Glacier.pine
#check @MIPStar.Connes.Phase3Gap.Glacier.elm
#check @MIPStar.Connes.Phase3Gap.Glacier.oak
#check @MIPStar.Connes.Phase3Gap.Glacier.aspen
#check @MIPStar.Connes.Phase3Gap.Glacier.ash
#check @MIPStar.Connes.Phase3Gap.Glacier.maple
#check @MIPStar.Connes.Phase3Gap.Glacier.cedar
#check @MIPStar.Connes.Phase3Gap.Glacier.fir
#check @MIPStar.Connes.Phase3Gap.Glacier.spruce
#check @MIPStar.Connes.Phase3Gap.Glacier.plainFold
#check @MIPStar.Connes.Phase3Gap.Glacier.plainBraid
#check @MIPStar.Connes.Phase3Gap.Glacier.plainSaber
#check @MIPStar.Connes.Phase3Gap.Glacier.plainEqual
#check @MIPStar.Connes.Phase3Gap.Glacier.plainLeft
#check @MIPStar.Connes.Phase3Gap.Glacier.plainRight
#check @MIPStar.Connes.Phase3Small.Half.uniform
#check @MIPStar.Connes.Phase3Small.Foil.uniform
#check @MIPStar.Connes.Phase3Small.Knot.uniform
#check @MIPStar.Connes.Phase3Small.Bend.uniform
#check @MIPStar.Connes.Phase3Small.Cord.uniform
#check @MIPStar.Connes.Phase3Small.Reed.uniform
#check @MIPStar.Connes.Phase3Small.Flint.uniform
#check @MIPStar.Connes.Phase3Small.Pearl.uniform
#check @MIPStar.Connes.Phase3Small.Star.uniform
#check @MIPStar.Connes.Phase3Small.Lark.uniform
#check @MIPStar.Connes.Phase3Small.Quill.uniform
#check @MIPStar.Connes.Phase3Small.Gull.uniform
#check @MIPStar.Connes.Phase3Small.Wren.uniform
#check @MIPStar.Connes.Phase3Small.Finch.uniform
#check @MIPStar.Connes.Phase3Small.Tern.uniform
#check @MIPStar.Connes.Phase3Small.Kite.uniform
#check @MIPStar.Connes.Phase3Small.Plover.uniform
#check @MIPStar.Connes.Phase3Small.Murre.uniform
#check @MIPStar.Connes.Phase3Small.Auk.uniform
#check @MIPStar.Connes.Phase3Small.Falcon.uniform
#check @MIPStar.Connes.Phase3Small.Heron.uniform
#check @MIPStar.Connes.Phase3Small.Pipit.uniform
#check @MIPStar.Connes.Phase3Small.Rook.uniform
#check @MIPStar.Connes.Phase3Small.Kestrel.uniform
#check @MIPStar.Connes.Phase3Small.Merlin.uniform
#check @MIPStar.Connes.Phase3Small.Cygnet.uniform
#check @MIPStar.Connes.Phase3Gap.Four.unit_weights
#check @MIPStar.Connes.Phase3Gap.Five.unit_weights
#check @MIPStar.Connes.Phase3Gap.Hex.unit_weights
#check @MIPStar.Connes.Phase3Gap.Sept.unit_weights
#check @MIPStar.Connes.Phase3Gap.Oct.unit_weights
#check @MIPStar.Connes.Phase3Gap.Woven.unit_weights
#check @MIPStar.Connes.Phase3Gap.Loom.unit_weights
#check @MIPStar.Connes.Phase3Gap.Bay.unit_weights
#check @MIPStar.Connes.Phase3Gap.Jet.unit_weights
#check @MIPStar.Connes.Phase3Gap.Spur.unit_weights
#check @MIPStar.Connes.Phase3Gap.Drake.unit_weights
#check @MIPStar.Connes.Phase3Gap.QuayFive.unit_weights
#check @MIPStar.Connes.Phase3Gap.QuaySix.unit_weights
#check @MIPStar.Connes.Phase3Gap.QuaySeven.unit_weights
#check @MIPStar.Connes.Phase3Gap.QuayEight.unit_weights
#check @MIPStar.Connes.Phase3Gap.QuayNine.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockEleven.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockTwelve.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockFourteen.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockSixteen.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockEighteen.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockTwentyFour.unit_weights
#check @MIPStar.Connes.Phase3Gap.DockThirtyTwo.unit_weights
#check @MIPStar.Connes.Phase3Gap.Twill.unit_weights
#check @MIPStar.Connes.Phase3Gap.BraidFive.unit_weights
#check @MIPStar.Connes.Phase3Gap.BraidSix.unit_weights
#check @MIPStar.Connes.Phase3Gap.BraidSeven.unit_weights
#check @MIPStar.Connes.Phase3Gap.BraidNine.unit_weights
#check @MIPStar.Connes.Phase3Gap.Pine.unit_weights
#check @MIPStar.Connes.Phase3Gap.Elm.unit_weights
#check @MIPStar.Connes.Phase3Gap.Oak.unit_weights
#check @MIPStar.Connes.Phase3Gap.Aspen.unit_weights
#check @MIPStar.Connes.Phase3Gap.Ash.unit_weights
#check @MIPStar.Connes.Phase3Gap.Maple.unit_weights
#check @MIPStar.Connes.Phase3Gap.Cedar.unit_weights
#check @MIPStar.Connes.Phase3Gap.Fir.unit_weights
#check @MIPStar.Connes.Phase3Gap.Spruce.unit_weights
#check @MIPStar.Connes.Phase3Wing.Nest.unit_weights

#print MIPStar.Connes.Duo.Result
#print MIPStar.Connes.Phase3Gap.Five.Result
#print MIPStar.Connes.Phase3Gap.Bundle.Result
#print MIPStar.Connes.Tradeoff.Single.Result
#print MIPStar.Connes.Tradeoff.SingleRect.Result
#print MIPStar.Connes.Phase3Weft.Result
#print MIPStar.Connes.Phase3Wing.RectResult
#print MIPStar.Connes.Phase3Wing.Harp.Result
#print MIPStar.Connes.Phase3Wing.Lace.Result
#print MIPStar.Connes.Phase3Gap.Binary.Result
#print MIPStar.Connes.Phase3Wing.Nest.Result

/-- Executable comparison. The Lean proofs have no file input. -/
private def verify (file name : String) (g : MIPStar.CGame) : IO Unit := do
  let header := s!"G {name} {g.nX} {g.nY} {g.nA} {g.nB}"
  let weights := g.weights.map fun (x,y,w) => s!"W {x} {y} {w}"
  let wins := g.wins.map fun (x,y,a,b) => s!"V {x} {y} {a} {b}"
  let actual := String.intercalate "\n" (header :: (weights ++ wins)) ++ "\n"
  unless actual.toUTF8 == (← IO.FS.readBinFile s!"data/frontier/{file}.txt") do
    throw (IO.userError s!"Table mismatch for {file}")
  IO.println s!"Matched {file}.txt, {header}, {weights.length} weights and {wins.length} wins."

#eval verify "Half" "partial" Phase3Small.Half.small
#eval verify "Foil" "Foil" Phase3Small.Foil.small
#eval verify "Knot" "Knot" Phase3Small.Knot.small
#eval verify "Bend" "Bend" Phase3Small.Bend.small
#eval verify "Cord" "Cord" Phase3Small.Cord.small
#eval verify "Reed" "Reed" Phase3Small.Reed.small
#eval verify "Flint" "Flint" Phase3Small.Flint.small
#eval verify "Pearl" "Pearl" Phase3Small.Pearl.small
#eval verify "Star" "Star" Phase3Small.Star.small
#eval verify "Lark" "Lark" Phase3Small.Lark.small
#eval verify "Quill" "Quill" Phase3Small.Quill.small
#eval verify "Gull" "Gull" Phase3Small.Gull.small
#eval verify "Wren" "Wren" Phase3Small.Wren.small
#eval verify "Finch" "Finch" Phase3Small.Finch.small
#eval verify "Tern" "Tern" Phase3Small.Tern.small
#eval verify "Kite" "Kite" Phase3Small.Kite.small
#eval verify "Plover" "Plover" Phase3Small.Plover.small
#eval verify "Murre" "Murre" Phase3Small.Murre.small
#eval verify "Auk" "Auk" Phase3Small.Auk.small
#eval verify "Falcon" "Falcon" Phase3Small.Falcon.small
#eval verify "Heron" "Heron" Phase3Small.Heron.small
#eval verify "Pipit" "Pipit" Phase3Small.Pipit.small
#eval verify "Rook" "Rook" Phase3Small.Rook.small
#eval verify "Kestrel" "Kestrel" Phase3Small.Kestrel.small
#eval verify "Merlin" "Merlin" Phase3Small.Merlin.small
#eval verify "Cygnet" "Cygnet" Phase3Small.Cygnet.small
#eval verify "Four" "Four" Phase3Gap.Four.small
#eval verify "Five" "Five" Phase3Gap.Five.small
#eval verify "Hex" "Hex" Phase3Gap.Hex.small
#eval verify "Sept" "Sept" Phase3Gap.Sept.small
#eval verify "Oct" "Oct" Phase3Gap.Oct.small
#eval verify "Woven" "Woven" Phase3Gap.Woven.small
#eval verify "Loom" "Loom" Phase3Gap.Loom.small
#eval verify "Bay" "Bay" Phase3Gap.Bay.small
#eval verify "Jet" "Jet" Phase3Gap.Jet.small
#eval verify "Spur" "Spur" Phase3Gap.Spur.small
#eval verify "Drake" "Drake" Phase3Gap.Drake.small
#eval verify "QuayFive" "QuayFive" Phase3Gap.QuayFive.small
#eval verify "QuaySix" "QuaySix" Phase3Gap.QuaySix.small
#eval verify "QuaySeven" "QuaySeven" Phase3Gap.QuaySeven.small
#eval verify "QuayEight" "QuayEight" Phase3Gap.QuayEight.small
#eval verify "QuayNine" "QuayNine" Phase3Gap.QuayNine.small
#eval verify "DockEleven" "DockEleven" Phase3Gap.DockEleven.small
#eval verify "DockTwelve" "DockTwelve" Phase3Gap.DockTwelve.small
#eval verify "DockFourteen" "DockFourteen" Phase3Gap.DockFourteen.small
#eval verify "DockSixteen" "DockSixteen" Phase3Gap.DockSixteen.small
#eval verify "DockEighteen" "DockEighteen" Phase3Gap.DockEighteen.small
#eval verify "DockTwentyFour" "DockTwentyFour" Phase3Gap.DockTwentyFour.small
#eval verify "DockThirtyTwo" "DockThirtyTwo" Phase3Gap.DockThirtyTwo.small
#eval verify "Twill" "Twill" Phase3Gap.Twill.small
#eval verify "BraidFive" "BraidFive" Phase3Gap.BraidFive.small
#eval verify "BraidSix" "BraidSix" Phase3Gap.BraidSix.small
#eval verify "BraidSeven" "BraidSeven" Phase3Gap.BraidSeven.small
#eval verify "BraidNine" "BraidNine" Phase3Gap.BraidNine.small
#eval verify "Pine" "Pine" Phase3Gap.Pine.small
#eval verify "Elm" "Elm" Phase3Gap.Elm.small
#eval verify "Oak" "Oak" Phase3Gap.Oak.small
#eval verify "Aspen" "Aspen" Phase3Gap.Aspen.small
#eval verify "Ash" "Ash" Phase3Gap.Ash.small
#eval verify "Maple" "Maple" Phase3Gap.Maple.small
#eval verify "Cedar" "Cedar" Phase3Gap.Cedar.small
#eval verify "Fir" "Fir" Phase3Gap.Fir.small
#eval verify "Spruce" "Spruce" Phase3Gap.Spruce.small
#eval verify "Nest" "nest" Phase3Wing.Nest.game
#eval verify "First" "First" Double.First.small
#eval verify "Borrow" "Borrow" Shard.Borrow.small
#eval verify "SaberCase" "SaberCase" Shard.SaberCase.small
#eval verify "Shard55" "Shard55" Tradeoff.Shard55.small
#eval verify "Single10" "Single10" Tradeoff.Single10.game
#eval verify "Single11" "Single11" Tradeoff.Single11.game
#eval verify "Single13x8" "Single13x8" Tradeoff.Single13x8.game
#eval verify "Single14x8" "Single14x8" Tradeoff.Single14x8.game
#eval verify "Single17x12" "Single17x12" Tradeoff.Single17x12.game
#eval verify "SingleWing" "SingleWing" Tradeoff.SingleWing.game
#eval verify "Span" "Span" BlockWing.Span.smaller
#eval verify "Fold65" "Fold65" Fold65.table.game
#eval verify "Braid" "Braid" Braid.Frame.table.game
#eval verify "Saber" "Saber" Saber.table.game
#eval verify "Equal" "Equal" Weft.Equal.board.game
#eval verify "SaberLeft" "SaberLeft" Tradeoff.Saber39x40.board.game
#eval verify "SaberRight" "SaberRight" Saber.Balance.board.game
#eval verify "Harp" "harp" Phase3Wing.Harp.game
#eval verify "Twine" "twine" Twine.Short.game
#eval verify "Taper" "taper" Taper.Line.game
#eval verify "LoomBalanced" "loombalanced" Phase3Wing.Loom.balanced
#eval verify "LoomThin" "loomthin" Phase3Wing.Loom.thin
