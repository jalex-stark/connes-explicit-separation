import Connes.GapFormal.EncodingReady

/-! costpacked.tex. The two plain square prompts, joint prompt and mirror prompt. -/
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

/-- The second square role fits the common width allowance (sec:packed). -/
lemma second : Fits w i (.two : Role L) := by
  let p (u : Raw F) := u.1.1
  have h : Function.Surjective p := fun v => ⟨((v,0),0),rfl⟩
  refine ⟨project (Input.fields word) p h le_rfl,?_⟩
  intro T c z hz
  exact (Input.full_fields word).get (u:=fun x => p (z x)) hz

/-- Each third role uses the same allowance as the second (sec:packed). -/
lemma third (l : L) : Fits w i (.three l) := second (L:=L) w i

/-- The joint prompt fits with its paired data (sec:packed). -/
lemma joint : Fits w i (.ask : Role L) := by
  let p (u : Raw F) := (u.1.2,u.2)
  have h : Function.Surjective p := fun v => ⟨((0,v.1),v.2),rfl⟩
  have k : Width F ((Query F × Board F) × Reply F) (4060*65536) := label.pair reply
  refine ⟨project (Input.fields k) p h le_rfl,?_⟩
  intro T c z hz
  have f := (Input.full_fields k).get (u:=fun x => p (z x)) hz
  exact ⟨f.fst,f.snd⟩

/-- The mirror prompt fits the common allowance (sec:packed). -/
lemma mirror : Fits w i (.mirror : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  refine ⟨project (Input.fields label) p h le_rfl,?_⟩
  intro T c z hz
  exact (Input.full_fields label).get (u:=fun x => p (z x)) hz

#print axioms second
#print axioms third
#print axioms joint
#print axioms mirror
end MIPStar.GapFormal.ScalePrice.Encoding
