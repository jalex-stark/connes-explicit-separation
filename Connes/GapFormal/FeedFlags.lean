import Connes.GapFormal.FeedSlots

/-! costfirst.tex. The adaptive flag and direction block. -/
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

variable (m : Mode)

/-- Read the direction and the active flag linearly for the selected mode (sec:intermediate). -/
def seeFlag : Flags F →ₗ[F] Info F where
  toFun s := let x := (side (F:=F) i).get s.2
             (x.1,byMode m s.1 x.2)
  map_add' x y := by cases m <;> simp [byMode]; rfl
  map_smul' t x := by cases m <;> simp [byMode]; rfl

/-- Insert the direction and flag into the entries read by that mode (sec:intermediate). -/
def putFlag : Info F →ₗ[F] Flags F where
  toFun x := let y := sectionFlag m x.2
             (y.1,(side (F:=F) i).put (x.1,y.2))
  map_add' x y := by
    cases i <;> cases m <;> simp [side,sectionFlag] <;> rfl
  map_smul' t x := by
    cases i <;> cases m <;> simp [side,sectionFlag] <;> rfl

/-- A private pivot is used for the flag only on skip (sec:intermediate). -/
def middle : Access F (Flags F) (Info F) where
  get := seeFlag i m
  put := putFlag i m
  back x := by
    simp only [seeFlag,putFlag,LinearMap.coe_mk,AddHom.coe_mk,Access.back]
    cases m <;> rfl

/-- Choose the second block readout from the pilot (sec:intermediate). -/
def second (x : F) := middle (F:=F) i (play d x)

#print axioms middle
#print axioms second
end MIPStar.GapFormal.ScalePrice.Feed
