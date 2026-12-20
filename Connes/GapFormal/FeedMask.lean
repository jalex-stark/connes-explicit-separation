import Connes.GapFormal.FeedFlags

/-! costfirst.tex. Diagonal pivot masks on the geometry fields. -/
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
variable (m : Mode) (t : Bool) (u : V F)

/-- Zero the challenge coordinates at and after a given stage (sec:intermediate). -/
def before (j : Step) : V F →ₗ[F] V F where
  toFun z i := if i < j then z i else 0
  map_add' x y := by funext k; by_cases h : k < j <;> simp [h]
  map_smul' l x := by funext k; by_cases h : k < j <;> simp [h]

/-- Keep the indicated address and zero the other one (sec:intermediate). -/
def pick (t : Bool) : First.Pair F →ₗ[F] First.Pair F :=
  if t then LinearMap.prodMap 0 LinearMap.id else LinearMap.prodMap LinearMap.id 0

/-- Select the geometry fields visible at the current mode and flag (sec:intermediate). -/
def mask : Geo F →ₗ[F] Geo F :=
  match m with
  | .line => (pick t).prodMap (LinearMap.prodMap 0 (LinearMap.id.prodMap 0))
  | .full => LinearMap.id
  | .prior j => LinearMap.id.prodMap (LinearMap.id.prodMap ((before j).prodMap 0))
  | .skip => 0

/-- The prefix projection is idempotent (sec:intermediate). -/
lemma before_twice (j : Step) (z : V F) : before j (before j z) = before j z := by
  funext k
  by_cases h : k < j <;> simp [before,h]

/-- The full visibility mask is idempotent (sec:intermediate). -/
lemma twice (x : Geo F) : mask m t (mask m t x) = mask m t x := by
  cases m <;> cases t <;> simp [mask,pick,before_twice]

/-- Place a direction in the origin field only for a line mode (sec:intermediate). -/
def onLine : V F →ₗ[F] Geo F :=
  if m = .line then
    (0 : V F →ₗ[F] First.Pair F).prod ((0 : V F →ₗ[F] First.Weight F).prod
      ((LinearMap.id : V F →ₗ[F] V F).prod 0))
  else 0

/-- The visibility mask fixes the inserted direction field (sec:intermediate). -/
lemma on (z : V F) : mask m t (onLine m z) = onLine m z := by
  cases m <;> cases t <;> simp [mask,pick,onLine]

#print axioms twice
#print axioms on
end MIPStar.GapFormal.ScalePrice.Feed
