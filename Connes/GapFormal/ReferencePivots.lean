import Connes.GapFormal.ReferenceShift

/-! costcircuit.tex. Whole pivot fields and the only off-diagonal term. -/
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


/-- Geometry and padding in the local reference block (sec:packing). -/
abbrev Local (F : Type) := Geo F × Fill F

/-- Compute the pivot projection in the four fields of the block (sec:packing). -/
lemma pivots (m : Mode) (t : Bool) (u : V F) (z : Local F) :
    (geometry m t u).put ((geometry m t u).get z) =
    (mask m t z.1 - z.2.1 • onLine m u,0,z.2.2.1 - mask m t z.2.2.1,z.2.2.2) := by
  simp only [geometry,expose,locate,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_add,
    map_smul,twice,on,sub_self,add_zero]
  congr 2
  abel

/-- Restriction of the character to the main geometry (sec:packing). -/
def main (l : Dual F (Local F)) := l.comp (LinearMap.inl F (Geo F) (Fill F))

/-- Restriction to the geometry stored in the filler (sec:packing). -/
def filler (l : Dual F (Local F)) :=
  ((l.comp (LinearMap.inr F (Geo F) (Fill F))).comp
    (LinearMap.inr F F (Geo F × Pad F))).comp (LinearMap.inl F (Geo F) (Pad F))

/-- Separate the two masks, the private shift and the padding in the kernel evaluation
(sec:packing). -/
lemma split (m : Mode) (t : Bool) (u : V F) (l : Dual F (Local F)) (z : Local F) :
    l ((geometry m t u).ker z) =
      l z - (main l (mask m t z.1) - z.2.1 * main l (onLine m u) +
        (filler l z.2.2.1 - filler l (mask m t z.2.2.1)) + l (0,0,0,z.2.2.2)) := by
  simp only [Access.ker_app,pivots,main,filler,LinearMap.comp_apply,
    LinearMap.inl_apply,LinearMap.inr_apply,← smul_eq_mul,← map_smul,← map_add,← map_sub]
  simp only [Prod.mk_sub_mk,Prod.smul_mk,Prod.mk_add_mk,sub_zero,
    zero_add,add_zero,smul_zero]
  rw [map_smul]

#print axioms pivots
#print axioms split
end MIPStar.GapFormal.ScalePrice.Reference
