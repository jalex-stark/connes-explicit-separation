import Connes.GapFormal.FeedReads

/-! costpacked.tex. Counting field coordinates by cardinality. -/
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


/-- An equality of cardinalities, used also to choose linear coordinate systems (sec:packed). -/
def Width (F A : Type) [Fintype F] [Fintype A] (n : ℕ) :=
  Fintype.card A = Fintype.card F ^ n

namespace Width
variable {F A B : Type} [Fintype F] [Fintype A] [Fintype B] {m n : ℕ}

/-- One field element has width one in field coordinates (sec:packed). -/
lemma unit : Width F F 1 := (pow_one _).symm

/-- Product widths add (sec:packed). -/
lemma pair (a : Width F A m) (b : Width F B n) : Width F (A × B) (m+n) := by
  unfold Width at *
  rw [Fintype.card_prod,a,b,pow_add]

/-- A vector's width is its length times its entry width (sec:packed). -/
lemma vec [DecidableEq B] (a : Width F A m) (b : Fintype.card B = n) :
    Width F (B → A) (m*n) := by
  unfold Width at *
  rw [Fintype.card_fun,a,b,pow_mul]

/-- An array of field entries has width equal to its length (sec:packed). -/
lemma arr (n : ℕ) : Width F (Fin n → F) n :=
  by rw [Width,Fintype.card_fun,Fintype.card_fin]

/-- Compute the field width of an old quadratic address (sec:packed). -/
lemma addr : Width F (First.Addr F) 171 := Power.Seed.size

/-- A selector point and linear weights occupy 157 field entries (sec:packed). -/
lemma weight : Width F (First.Weight F) 157 :=
  (arr 153).pair (show Width F (First.Index → F) (1*4) from unit.vec (by
    simp [First.Index]))

/-- All the shared geometry fields occupy 721 entries (sec:packed). -/
lemma geo : Width F (Geo F) 721 :=
  (addr.pair addr).pair (weight.pair ((arr 153).pair (arr 69)))

end Width
#print axioms Width.geo
end MIPStar.GapFormal.ScalePrice.Feed
