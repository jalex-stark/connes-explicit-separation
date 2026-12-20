import Connes.GapFormal.ReferenceBlocks

/-! costcircuit.tex. Diagonal map for the prefix of the point. -/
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

/-- Linear mask on the coordinates shown in each mode (sec:packing). -/
def visible (m : Mode) : V F →ₗ[F] V F :=
  match m with
  | .line | .full => LinearMap.id
  | .prior j => before j
  | .skip => 0

omit [Fintype F] [CharP F 2] in
/-- Keep a coordinate in a visible position and set it to zero in a hidden position
(sec:packing). -/
lemma single (m : Mode) (i : Step) (x : F) :
    visible m (Pi.single i x) =
    if Wiring.shown i m then Pi.single i x else 0 := by
  cases m with
  | prior j =>
    funext k
    by_cases h : k = i
    · subst k
      by_cases e : i < j <;> simp [visible,before,Wiring.shown,e]
    by_cases e : i < j <;> simp [visible,before,Wiring.shown,Pi.single_eq_of_ne h,e]
  | _ => simp [visible,Wiring.shown]

include r in
/-- Restrict a character to the visible point coordinates (sec:packing). -/
lemma restrict {l : X → Dual F (V F)} (h : Knows a l) (v : Lookup a m) :
    Can a (153*4) (fun b => Applied b l (fun x => visible (m x))) := by
  let f (i : Step) (x : X) :=
    if Wiring.shown i (m x) then l x (Pi.single i 1) else 0
  have u := Can.each (R:=fun i b => Seen b (f i))
    fun i => Wiring.scalar r v (Wiring.shown i) (h (Pi.single i 1)) (Seen.const 0)
  refine u.map fun b _ q => basis (LinearEquiv.refl F (V F)) fun i =>
    (q i).congr fun x => ?_
  simp only [f,LinearMap.comp_apply,LinearEquiv.refl_symm,LinearEquiv.refl_apply,single]
  split <;> simp

#print axioms single
#print axioms restrict
end MIPStar.GapFormal.ScalePrice.Reference
