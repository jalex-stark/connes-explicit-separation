import Connes.GapFormal.FeedBlocks

/-! sec:packed. The adaptive block sampler with a padded head. -/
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

variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
variable (a : Access F A X) (b : X → Access F B Y) (c : X → Y → Access F C Z)
local notation "S₁" => A × B × C
local notation "Q₁" => X × Y × Z

/-- Three successive linear blocks with all previous outputs available (sec:packed). -/
def triple : Plan F (Q₁) (S₁) where
  ask := visit a b c
  head := firsts
  piece := chunk F A B C
  kern := kernel a b c
  cut i q := (kernel a b c q).comp (chunk F A B C i)
  base := back a b c
  split s := by simp [chunk]
  project q s := by simp only [kernel,LinearMap.prodMap_apply,Access.proj]
  localize q i s := by
    fin_cases i <;> simp [kernel,chunk,firsts]
  subset i q s := by
    fin_cases i <;> simp [kernel,chunk]
    rfl
  stable s k := stable a b c s k
  section_eq s := by
    simp only [back,visit,kernel,LinearMap.prodMap_apply,Prod.mk_add_mk,Access.restore]
  earlier s i k := earlier a b c s k i

/-- The adaptive sampler meets the three-block requirements with padded prefixes (sec:packed). -/
lemma blocks : Bell.Blocks (triple a b c) := by
  intro i k
  fin_cases i <;> simp [triple,chunk]

#print axioms triple
#print axioms blocks
end MIPStar.GapFormal.ScalePrice.Feed
