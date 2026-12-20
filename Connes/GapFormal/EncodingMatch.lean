import Connes.GapFormal.EncodingPadding

/-! costpacked.tex. Transmit every comparison in at most 3,600 fields per slot. -/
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


/-- Coordinates available for a single comparison (sec:packed). -/
abbrev Lane := Fin (3600*65536)

/-- One common comparison row for a pair of prompts. It is allowed to depend on both addresses,
while each answer uses only its local record (sec:packed). -/
def Match (a : Bank F X) (b : Bank F Y) (q : X → Y → Bool) :=
  ∃ u : X → Lane → F, ∃ v : Y → Lane → F,
    View a u ∧ View b v ∧ ∀ x y, q x y = false ↔ u x = v y

/-- Transpose a mismatch test and exchange its two banks (sec:packed). -/
lemma Match.flip {q : X → Y → Bool} (h : Match a b q) :
    Match b a (fun y x => q x y) := by
  obtain ⟨u,v,f,g,k⟩ := h
  exact ⟨v,u,g,f,fun y x => (k x y).trans eq_comm⟩

/-- Represent unconditional agreement by constant summaries (sec:packed). -/
lemma trivial_match : Match a b (fun _ _ => false) :=
  ⟨fun _ => 0,fun _ => 0,View.const _,View.const _,fun _ _ => iff_of_true rfl rfl⟩

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype F] [Fintype A]
    [DecidableEq A] {n : ℕ} {u : X → A} {v : Y → A}

/-- Compare two visible vectors by equality of padded coordinates (sec:packed). -/
lemma compare (s : Width F A n) (k : n ≤ 3600*65536) (h : View a u) (g : View b v) :
    Match a b (fun x y => decide (u x ≠ v y)) := by
  let e := coords s
  let p : Fin n ↪ Lane := Fin.castLEEmb k
  refine ⟨fun x => pad p (e (u x)),fun y => pad p (e (v y)),?_,?_,?_⟩
  · exact pad_seen p fun i => ((h.linear e.toLinearMap).atIndex i).seen
  · exact pad_seen p fun i => ((g.linear e.toLinearMap).atIndex i).seen
  intro x y
  rw [decide_eq_false_iff_not,not_not,equal,e.injective.eq_iff]

#print axioms Match.flip
#print axioms trivial_match
#print axioms compare
end MIPStar.GapFormal.ScalePrice.Encoding
