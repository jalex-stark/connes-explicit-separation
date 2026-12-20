import Connes.GapFormal.FeedMany

/-! costfirst.tex. Reordering the slot, with 175 unused fields. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] (d : Control F) (i : Side)

/-- One value of a given type for each player (sec:intermediate). -/
abbrev Sides (A : Type) := A × A
/-- A direction and one field entry (sec:intermediate). -/
abbrev Info (F : Type) := V F × F
/-- Two common flags and both local direction records (sec:intermediate). -/
abbrev Flags (F : Type) := Sides F × Sides (Info F)
/-- Filler parameter, geometry and private padding (sec:intermediate). -/
abbrev Fill (F : Type) := F × Geo F × Pad F
/-- Extra field coordinates unused by the sampler (sec:intermediate). -/
abbrev ExtraPad (F : Type) := Fin 175 → F
/-- Shared geometry and both private filler blocks with the extra coordinates (sec:intermediate). -/
abbrev Details (F : Type) := Geo F × Sides (Fill F) × ExtraPad F
/-- Seed of a single slot laid out in the three sampling blocks (sec:intermediate). -/
abbrev Vault (F : Type) := Sides F × Flags F × Details F

/-- Flattening agrees with the seed used by the single-slot game (sec:intermediate). -/
def reorder (F : Type) : Vault F ≃ Seed F × ExtraPad F where
  toFun v := (((v.2.1.1,v.2.2.1),(v.1.1,v.2.1.2.1,v.2.2.2.1.1),
    (v.1.2,v.2.1.2.2,v.2.2.2.1.2)),v.2.2.2.2)
  invFun v := ((v.1.2.1.1,v.1.2.2.1),(v.1.1.1,v.1.2.1.2.1,v.1.2.2.2.1),
    v.1.1.2,(v.1.2.1.2.2,v.1.2.2.2.2),v.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recover the protocol seed from the rearranged padded seed (sec:intermediate). -/
def seed (v : Vault F) := (reorder F v).1

/-- Project to one player with zero on the other side as section (sec:intermediate). -/
def side {A : Type} [AddCommGroup A] [Module F A] (i : Side) : Access F (Sides A) A :=
  if i then
    ⟨LinearMap.snd F A A,LinearMap.inr F A A,fun _ => rfl⟩
  else
    ⟨LinearMap.fst F A A,LinearMap.inl F A A,fun _ => rfl⟩

/-- Read the first pilot block of the selected player (sec:intermediate). -/
def pilot (i : Side) : Access F (Sides F) F := side i

/-- Select a common flag or a private filler according to the mode (sec:intermediate). -/
def byMode (m : Mode) (s : Sides F) (a : F) : F :=
  match m with
  | .line => s.1
  | .full | .prior _ => s.2
  | .skip => a

/-- Choose the field entries giving the prescribed flag in each mode (sec:intermediate). -/
def sectionFlag (m : Mode) (b : F) : Sides F × F :=
  match m with
  | .line => ((b,0),0)
  | .full | .prior _ => ((0,b),0)
  | .skip => ((0,0),b)

#print axioms reorder
#print axioms side
end MIPStar.GapFormal.ScalePrice.Feed
