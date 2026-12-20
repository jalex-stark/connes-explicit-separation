import Connes.GapFormal.EncodingBasic

/-! costpacked.tex. The reference prompt uses the opposite joint scheme. -/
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

variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable (i : Side)

/-- Encode a reference with the opposite joint layout (sec:packed). -/
lemma reference (s : w.d = switches w.e) (j : Fin 3) : Fits w i (.ref j : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  obtain ⟨l,k,f⟩ := Reference.reference_input w.p i j w.e w.r
  refine ⟨project l p h le_rfl,?_⟩
  intro T c z hz
  have t : l.Has c (fun x => p (z x)) := hz
  refine ⟨k.get t,?_⟩
  rw [s]
  exact (f.pull (fun x => p (z x))).mono t

#print axioms reference
end MIPStar.GapFormal.ScalePrice.Encoding
