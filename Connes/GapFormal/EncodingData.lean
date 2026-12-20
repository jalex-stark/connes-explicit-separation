import Connes.GapFormal.EncodingReference

/-! costpacked.tex. Reassemble the sampler and the old readout on all old slots. -/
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

/-- Transpose the per-slot array while keeping the first character as data seed (sec:packed). -/
def arrange (u : Raw F) : (J → Wiring.Data F) × Board F :=
  (fun j => (u.1.1.1 j,u.2 j),u.1.1.2)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Every old slot array can be put in the chosen order (sec:packed). -/
lemma arranged : Function.Surjective (arrange (F:=F)) :=
  fun y => ⟨(((fun j => (y.1 j).1,y.2),0),fun j => (y.1 j).2),rfl⟩

variable {l : Input F (Wiring.Data F) 60347} {z : X → Raw F}

/-- Read both the old question and the accepted data from the arranged slots (sec:packed). -/
lemma observe (d : w.d = switches w.e) (k : Wiring.Observations w.r w.e w.c i l.bank)
    (h : (Input.vec J l).Has a (fun x => (arrange (z x)).1)) :
    View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
    View a (fun x => w.read i (z x).1.1.1 (z x).2) := by
  unfold Front.read
  rw [d]
  constructor
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    have e := (k.1.pull f).mono (Input.vec_at l h j)
    exact e.congr fun x => (actual_ask (switches w.e) i ((z x).1.1.1 j)).symm
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    exact (k.2.pull f).mono (Input.vec_at l h j)

#print axioms arranged
#print axioms observe
end MIPStar.GapFormal.ScalePrice.Encoding
