import Connes.GapFormal.FeedTriple

/-! costfree.tex. Independent copies with the same block order. -/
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


variable {F A X J : Type} [Field F] [AddCommGroup A] [Module F A] (p : Plan F X A)

/-- Apply a family of linear maps coordinatewise (sec:freegame). -/
def spread (l : J → A →ₗ[F] A) : (J → A) →ₗ[F] (J → A) where
  toFun s j := l j (s j)
  map_add' s t := funext fun j => map_add (l j) (s j) (t j)
  map_smul' c s := funext fun j => map_smul (l j) c (s j)

/-- Each block uses the corresponding block of every copy (sec:freegame). -/
def copies (J : Type) : Plan F (J → X) (J → A) where
  ask s j := p.ask (s j)
  head i q j := p.head i (q j)
  piece i := spread fun _ => p.piece i
  kern q := spread fun j => p.kern (q j)
  cut i q := spread fun j => p.cut i (q j)
  base q j := p.base (q j)
  split s := funext fun j => p.split (s j)
  project q s := funext fun j => p.project (q j) (s j)
  localize q i s := funext fun j => p.localize (q j) i (s j)
  subset i o s := funext fun j => p.subset i (o j) (s j)
  stable s k := funext fun j => p.stable (s j) (k j)
  section_eq s := funext fun j => p.section_eq (s j)
  earlier s i k := funext fun j => p.earlier (s j) i (k j)

/-- Independent copies of a sampler preserve the three-block structure (sec:freegame). -/
lemma many (h : Bell.Blocks p) (J : Type) : Bell.Blocks (copies p J) :=
  fun i k => funext fun j => h i (k j)

#print axioms copies
#print axioms many
end MIPStar.GapFormal.ScalePrice.Feed
