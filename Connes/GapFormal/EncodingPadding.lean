import Connes.GapFormal.EncodingFirst

/-! costpacked.tex. Embed observation vectors into the common summary row. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}


variable {I R : Type} {u : X → I → F} (p : I ↪ R)

/-- Exterior coordinates of all summary and residual rows are zero (sec:packed). -/
def pad (p : I ↪ R) (u : I → F) : R → F := Function.extend p u 0

/-- Padding preserves each occupied coordinate (sec:packed). -/
lemma padded (u : I → F) (i : I) : pad p u (p i) = u i :=
  p.injective.extend_apply u 0 i

/-- Two padded vectors coincide exactly when their inputs coincide (sec:packed). -/
lemma equal (u v : I → F) : pad p u = pad p v ↔ u = v := by
  constructor
  · intro h
    exact funext fun i => (padded p u i).symm.trans ((congrFun h (p i)).trans (padded p v i))
  · exact congrArg (pad p)

/-- Unoccupied coordinates are zero (sec:packed). -/
lemma exterior (u : I → F) (r : R) (h : ¬∃ i, p i = r) : pad p u r = 0 :=
  Function.extend_apply' (f:=p) u (0 : R → F) r h

/-- Padding preserves visibility in the bank (sec:packed). -/
lemma pad_seen [Fintype R] (h : ∀ i, Seen a (fun x => u x i)) :
    View a (fun x => pad p (u x)) := by
  apply View.fields
  intro r
  by_cases k : ∃ i, p i = r
  · obtain ⟨i,rfl⟩ := k
    exact (h i).congr fun x => (padded p (u x) i).symm
  · exact (Seen.const 0).congr fun x => (exterior p (u x) r k).symm

#print axioms equal
#print axioms pad_seen
end MIPStar.GapFormal.ScalePrice.Encoding
