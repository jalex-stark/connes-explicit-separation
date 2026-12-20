import Connes.GapFormal.FeedSize

/-! sec:packed. The complete game one step before the record reduction. -/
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


set_option maxRecDepth 2048
/-- Parameters shared by both endpoints and the verifier (sec:packed). -/
structure Front (F K : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] where
  r : Root F
  e : Frame F
  c : Check
  d : Control F
  G : Design F (Board F)
  p : Pairing F (Board F)
  h : Second.Names K

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

/-- Uncompressed fine answer with an old reply (sec:packed). -/
abbrev Raw (F : Type) := StagePlay.Answer (Query F) (Board F) (Reply F)
/-- All fine answers of the second quadratic power (sec:packed). -/
abbrev Book (F K : Type) := Second.Point K → Raw F

namespace Front
/-- Read the old summaries using the chosen first-game data (sec:packed). -/
def read := report w.r w.e w.c w.d

/-- Finite independent-question game built from the two samplers (sec:packed). -/
def base := StagePlay.free w.G w.p (plan w.d false) (plan w.d true)
  (w.read false) (w.read true)

/-- All-site game before storage exceptions (sec:packed). -/
def complete := Second.full w.h w.G w.p (plan w.d false) (plan w.d true)
  (w.read false) (w.read true)

/-- Game with an automatic pass on overfull addresses (sec:packed). -/
def packed : Game (Second.X K) (Second.Y K) (Book F K) (Book F K) :=
  Second.packed w.h w.G w.p (plan w.d false) (plan w.d true) (w.read false) (w.read true)

/-- The capped game has independent uniform questions (sec:packed). -/
lemma free : Power.Free w.packed := Second.free _ _ _ _ _ _ _

/-- The capped game's total question weight is nonzero (sec:packed). -/
lemma total : w.packed.total ≠ 0 := (Second.total _ _ _ _ _ _ _).trans_ne one_ne_zero

end Front
#print axioms Front.free
#print axioms Front.total
end MIPStar.GapFormal.ScalePrice.Feed
