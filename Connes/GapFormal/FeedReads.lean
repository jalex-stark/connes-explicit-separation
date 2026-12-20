import Connes.GapFormal.FeedLaw

/-! sec:packed. The two data summaries use only each local seed. -/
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
set_option maxRecDepth 2048
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] [Fintype F]
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- Vector of three-field comparisons across all intermediate coordinates (sec:packed). -/
abbrev Receipt (F : Type) := J → Triple F

/-- Read one side's comparison summary from the seed and reply (sec:packed). -/
def report (i : Side) (s : Board F) (a : Reply F) : Receipt F :=
  fun j => let z := actual r e c d (seed (s j))
           if i then z.2 (a j) else z.1 (a j)

/-- Equality of the two summary vectors is exactly the old product verifier (sec:packed). -/
lemma reads : StagePlay.Reads (plan d false) (plan d true)
    (report r e c d false) (report r e c d true) (intermediate r e c d) := by
  intro s a b
  simp only [intermediate,Game.pow,First.Slot.game,First.Slot.cell,question,First.Slot.visible_at,
    decide_eq_true_eq,report,funext_iff,Bool.false_eq_true,if_false,if_true]

#print axioms reads
end MIPStar.GapFormal.ScalePrice.Feed
