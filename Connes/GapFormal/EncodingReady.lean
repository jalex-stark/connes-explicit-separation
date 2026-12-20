import Connes.GapFormal.EncodingLayout

/-! costpacked.tex. Observations required of each endpoint of a position. -/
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

/-- Fields used in the merged square and data check. The data answer is for the old player on the
opposite side (sec:packed). -/
def FirstRow (i : Side) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.1) ∧ View a (fun x => (z x).2) ∧
  View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
  View a (fun x => w.read i (z x).1.1.1 (z x).2)

/-- The raw label is needed for the block comparison, its pullback for the joint comparison
(sec:packed). -/
def RefRow (i : Side) (j : Fin 3) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.2) ∧
    View a (fun x => w.p.pull ((plan w.d i).cut j (z x).1.2.1) (z x).1.2.2)

/-- All uses of a single local answer across all possible remote prompts. The side argument
identifies the old data and reference orientation (sec:packed). -/
def Ready (i : Side) (k : Role L) (a : Bank F X) (z : X → Raw F) : Prop :=
  match k with
  | .one => FirstRow w i a z
  | .two | .three _ => View a (fun x => (z x).1.1)
  | .ask => View a (fun x => (z x).1.2) ∧ View a (fun x => (z x).2)
  | .mirror => View a (fun x => (z x).1.2)
  | .ref j => RefRow w i j a z

/-- All active answer components must be accessible under arbitrary reindexing (sec:packed). -/
def Fits (i : Side) (k : Role L) :=
  ∃ l : Input F (Raw F) (Second.cost k * 65536),
    ∀ {T : Type} {c : Bank F T} {z : T → Raw F}, l.Has c z → Ready w i k c z

#print axioms Ready
#print axioms Fits
end MIPStar.GapFormal.ScalePrice.Encoding
