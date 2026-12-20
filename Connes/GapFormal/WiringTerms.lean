import Connes.GapFormal.WiringAnswer

/-! costfirst.tex. The two player-specific comparisons and legality fields. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)
variable {y : X → F} {w : X → First.Weight F}

/-- Reuse comparison tables in any larger bank (sec:intermediate). -/
lemma Tables.mono (h : Tables a r e c p z) (l : a ≤ b) : Tables b r e c p z :=
  fun d i j => (h d i j).mono l

omit [Fintype F] in
/-- Retain the available answer tests after enlarging the bank (sec:intermediate). -/
lemma Values.mono (h : Values a r y) (l : a ≤ b) : Values b r y :=
  ⟨fun i => (h.1 i).mono l,h.2.mono l⟩

/-- Require access to all comparison and legality terms for the two roles (sec:intermediate). -/
def Terms (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) (y : X → F) :=
  ∀ d i, Seen a (fun x => First.terms r e c d (p x) (z x) (y x) i)

/-- Interpolate one answer summary using four field products (sec:intermediate). -/
lemma component (h : Tables a r e c p z) (k : Values a r y) (d : Bool) (i : Fin 2) :
    Can a (4*4) (fun b =>
      Seen b (fun x => First.summary r e c d i (p x) (z x) (y x))) := by
  let t j x := tab r e c d i (p x) (z x) j
  let l (j : Fin 4) x := 1+(y x+r.sym j)^3
  exact (Seen.products r (u:=t) (v:=l) (h d i) k.1).map
    fun _ _ v => Seen.sum (u:=fun j x => t j x * l j x) v

/-- Compute all terms for both roles with sixteen field products (sec:intermediate). -/
lemma terms (h : Tables a r e c p z) (k : Values a r y) :
    Can a (16*4) (fun b => Terms b r e c p z y) := by
  let R (j : Bool × Fin 2) b :=
    Seen b (fun x => First.summary r e c j.1 j.2 (p x) (z x) (y x))
  have u := Can.each (R:=R) (fun j => component r e c h k j.1 j.2)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at u
  refine u.map fun b hb w d i => ?_
  rcases i with i|i
  · exact w (d,i)
  by_cases t : i = d
  · simp only [First.terms,t,if_true]
    exact k.2.mono hb
  simp only [First.terms,if_neg t]
  exact Seen.const _

#print axioms terms
end MIPStar.GapFormal.ScalePrice.Wiring
