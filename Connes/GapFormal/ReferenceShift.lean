import Connes.GapFormal.ReferenceMask

/-! costcircuit.tex. One extra column from the private shift. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)

variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

/-- Include a line shift in the geometry space (sec:packing). -/
def line : V F →ₗ[F] Geo F := onLine .line

omit [CharP F 2] [Fintype F] in
/-- The private shift is zero outside line mode (sec:packing). -/
lemma on_line (m : Mode) (u : V F) :
    onLine m u = if m = .line then line u else 0 := by
  cases m <;> simp [line,onLine]

include r in
/-- Evaluate the variable dot product using 153 products (sec:packing). -/
lemma dot {l : X → Dual F (V F)} (h : Knows a l) (g : View a u) :
    Can a (153*4) (fun b => Seen b (fun x => l x (u x))) := by
  have k := Seen.products r (u:=fun i x => u x i) (v:=fun i x => l x (Pi.single i 1))
    (fun i => (g.atIndex i).seen) (fun i => h _)
  refine k.map fun _ _ j =>
    (Seen.sum (u:=fun i x => u x i * l x (Pi.single i 1)) j).congr fun x => ?_
  exact (expansion (LinearEquiv.refl F (V F)) (u x) (l x)).symm

include r in
/-- Gate the private shift evaluation with one extra product (sec:packing). -/
lemma shift {l : X → Dual F (Geo F)} (h : Knows a l) (k : Lookup a m) (g : View a u) :
    Can a (154*4) (fun b => Seen b (fun x => l x (onLine (m x) (u x)))) := by
  refine (dot r (h.comp line) g).seq (n:=4) fun b hb d => ?_
  refine (Wiring.scalar r (k.mono hb) (· = .line) d (Seen.const 0)).map ?_
  intro _ _ f
  exact f.congr fun x => by by_cases t : m x = .line <;> simp [t,on_line]

#print axioms dot
#print axioms shift
end MIPStar.GapFormal.ScalePrice.Reference
