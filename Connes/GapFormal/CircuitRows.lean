import Connes.GapFormal.FeedExists

/-! costpacked.tex. Cubic formulas on arbitrary finite arrays of cells. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- A legal expression must remain cubic under any assignment of the local cells to the final
record. Repeated indices are also allowed (sec:packed). -/
def Formula (f : (I → F) → F) := ∀ p : I → Cell, Cubic (fun v => f (v ∘ p))

namespace Formula
variable {f g : (I → F) → F}

/-- A single cell is a cubic formula (sec:packed). -/
lemma entry (i : I) : Formula (F:=F) (fun v => v i) := fun p => Cubic.entry (p i)

/-- The allowed powers of a cell are cubic formulas (sec:packed). -/
lemma power (i : I) (k : Fin 4) :
    Formula (F:=F) (fun v => v i ^ k.val) := fun p => Cubic.term (p i) k

/-- A constant has a cubic formula (sec:packed). -/
lemma const (c : F) : Formula (I:=I) (fun _ => c) := fun _ => Cubic.const _

/-- Add two cubic formulas (sec:packed). -/
lemma add (a : Formula f) (b : Formula g) : Formula (fun v => f v + g v) :=
  fun p => (a p).add (b p)

/-- Scale a cubic formula by a field constant (sec:packed). -/
lemma scale (c : F) (a : Formula f) : Formula (fun v => c * f v) :=
  fun p => Cubic.scale c (a p)

/-- Subtract cubic formulas (sec:packed). -/
lemma sub (a : Formula f) (b : Formula g) : Formula (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using a.add (b.scale (-1))

/-- Sum a finite family of cubic formulas (sec:packed). -/
lemma sum [Fintype J] {u : J → (I → F) → F}
    (a : ∀ j, Formula (u j)) : Formula (fun v => ∑ j, u j v) :=
  fun p => Cubic.sum (u:=fun j v => u j (v ∘ p)) fun j => a j p

/-- Read a formula through an arbitrary coordinate map (sec:packed). -/
lemma reindex (a : Formula f) (e : I → J) : Formula (fun v => f (v ∘ e)) :=
  fun p => a (p ∘ e)

end Formula
#print axioms Formula.power
#print axioms Formula.sum
#print axioms Formula.reindex
end MIPStar.GapFormal.ScalePrice.Circuit
