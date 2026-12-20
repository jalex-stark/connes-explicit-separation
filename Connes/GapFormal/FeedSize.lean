import Connes.GapFormal.FeedWidth

/-! costpacked.tex. Field counts for the three blocks, prompts and answers. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


namespace Width
variable {F : Type} [Fintype F]

/-- A direction record uses 154 field entries (sec:packed). -/
lemma info : Width F (Info F) 154 := (arr 153).pair unit

/-- The second block uses 310 entries (sec:packed). -/
lemma flags : Width F (Flags F) 310 := (unit.pair unit).pair (info.pair info)

/-- Each private filler uses 746 entries (sec:packed). -/
lemma fill : Width F (Fill F) 746 := unit.pair (geo.pair (arr 24))

/-- The last sampling block uses 2388 entries (sec:packed). -/
lemma details : Width F (Details F) 2388 := geo.pair ((fill.pair fill).pair (arr 175))

/-- A padded seed uses 2700 field entries (sec:packed). -/
lemma vault : Width F (Vault F) 2700 := (unit.pair unit).pair (flags.pair details)

/-- All 65536 padded seeds use 176947200 entries (sec:packed). -/
lemma board : Width F (Board F) 176947200 := vault.vec (Fintype.card_fin 65536)

/-- A physical prompt uses 900 entries (sec:packed). -/
lemma prompt : Width F (Prompt F) 900 := unit.pair (info.pair (geo.pair (arr 24)))

/-- A physical reply uses 460 entries (sec:packed). -/
lemma answer : Width F (Answer F) 460 := arr 460

/-- Each comparison triple uses three field entries (sec:packed). -/
lemma receipt : Width F (Triple F) 3 := (unit.pair unit).pair unit

end Width
#print axioms Width.vault
#print axioms Width.board
#print axioms Width.prompt
#print axioms Width.answer
#print axioms Width.receipt
end MIPStar.GapFormal.ScalePrice.Feed
