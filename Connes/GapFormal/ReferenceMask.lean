import Connes.GapFormal.ReferencePoint

/-! costcircuit.tex. All 721 coordinates of the geometry on a character. -/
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

/-- Address blocks enabled by the mode and tag (sec:packing). -/
def addresses (m : Mode) (t : Bool) : First.Pair F →ₗ[F] First.Pair F :=
  (enable F (Addr F) (Wiring.address false (kind m,t))).prodMap
    (enable F (Addr F) (Wiring.address true (kind m,t)))

/-- Block diagonal form of the geometry mask (sec:packing). -/
def diagonal (m : Mode) (t : Bool) : Geo F →ₗ[F] Geo F :=
  (addresses m t).prodMap ((enable F (First.Weight F) (Wiring.sharedWeight m)).prodMap
    ((visible m).prodMap (enable F (Stage.Report F) (m = .full))))

omit [CharP F 2] [Fintype F] in
/-- The diagonal construction agrees with the geometry mask (sec:packing). -/
lemma diag_eq (m : Mode) (t : Bool) : diagonal (F:=F) m t = mask m t := by
  cases m <;> cases t <;>
    simp [diagonal,addresses,enable,Wiring.sharedWeight,Wiring.address,kind,visible,mask,pick]

include r in
/-- Apply the mask using one product per geometry coordinate (sec:packing). -/
lemma masked {l : X → Dual F (Geo F)} (h : Knows a l)
    (v : Lookup a (fun x => (m x,t x))) :
    Can a (721*4) (fun b => Applied b l (fun x => mask (m x) (t x))) := by
  have f := v.map (fun z => (kind z.1,z.2))
  have y := v.map Prod.fst
  have h₁ := enabled r Width.addr h.fst.fst f (Wiring.address false)
  have h₂ := enabled r Width.addr h.fst.snd f (Wiring.address true)
  have h₃ := enabled r Width.weight h.snd.fst y Wiring.sharedWeight
  have h₄ := restrict r h.snd.snd.fst y
  have h₅ := enabled r (Width.arr 69) h.snd.snd.snd y (· = .full)
  refine ((h₁.pair h₂).pair (h₃.pair (h₄.pair h₅))).map ?_
  rintro b _ ⟨⟨v,w⟩,s,j,k⟩
  simp only [← diag_eq]
  exact Applied.prod (Applied.prod v w) (Applied.prod s (Applied.prod j k))

#print axioms diag_eq
#print axioms masked
end MIPStar.GapFormal.ScalePrice.Reference
