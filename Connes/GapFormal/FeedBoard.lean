import Connes.GapFormal.FeedGeom

/-! sec:packed. The sampler on the padded and repeated seed. -/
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

variable {F : Type} [Field F] (d : Control F) (i : Side)

/-- Read the details using only the local filler block (sec:packed). -/
def focus : Access F (Details F) (Geo F × Fill F) where
  get := LinearMap.id.prodMap
    ((side i).get.comp (LinearMap.fst F (Sides (Fill F)) (ExtraPad F)))
  put := LinearMap.id.prodMap
    ((LinearMap.inl F (Sides (Fill F)) (ExtraPad F)).comp (side i).put)
  back y := by simp only [LinearMap.prodMap_apply,LinearMap.comp_apply,
    LinearMap.fst_apply,LinearMap.inl_apply,LinearMap.id_apply,Access.back]

/-- Choose the last access from the pilot, direction and type bit (sec:packed). -/
def third (x : F) (y : Info F) : Access F (Details F) (Geo F × Pad F) :=
  (focus i).down (geometry (play d x) (bit d y.2) y.1)

/-- Three-block sampler producing one visible slot prompt (sec:packed). -/
def one : Plan F (Prompt F) (Vault F) := triple (pilot i) (second d i) (third d i)

/-- Index the 65536 intermediate coordinates (sec:packed). -/
abbrev J := Fin 65536
/-- Independent padded seeds of all intermediate slots (sec:packed). -/
abbrev Board (F : Type) := J → Vault F
/-- Complete question of the intermediate product (sec:packed). -/
abbrev Query (F : Type) := J → Prompt F
/-- Complete reply to the intermediate product (sec:packed). -/
abbrev Reply (F : Type) := J → Answer F

/-- Apply the same three-block order across the whole product (sec:packed). -/
def plan := copies (one d i) J

/-- The repeated sampler satisfies the block comparison requirements (sec:packed). -/
lemma pieces : Bell.Blocks (plan d i) := many _ (blocks _ _ _) _

#print axioms one
#print axioms pieces
end MIPStar.GapFormal.ScalePrice.Feed
