import Connes.GapFormal.EncodingMatch

/-! costpacked.tex. First-character, mirror and joint-data tests. -/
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
variable {u : X → Raw F} {v : Y → Raw F}

/-- Orientation of the local joint sampler (sec:packed). -/
def face (i : Side) := StagePlay.face w.p (plan w.d i) (w.read i)

/-- The joint view exposes the label and the reply (sec:packed). -/
def Joint (a : Bank F X) (u : X → Raw F) :=
  View a (fun x => (u x).1.2) ∧ View a (fun x => (u x).2)

open Connes.Dinur.BridgeHybrid (mismatch)

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Reduce a test to equality of two visible summaries of bounded width (sec:packed). -/
lemma check {A : Type} [AddCommGroup A] [Module F A] [Fintype A]
    {n : ℕ} {s : X → A} {t : Y → A} (h : Width F A n) (k : n ≤ 3600*65536)
    (l : View a s) (r : View b t) {q : X → Y → Bool}
    (e : ∀ x y, q x y = false ↔ s x = t y) : Match a b q := by
  obtain ⟨m,n,u,v,f⟩ := compare h k l r
  exact ⟨m,n,u,v,fun x y => (e x y).trans (by
    simpa only [decide_eq_false_iff_not,not_not] using f x y)⟩

/-- Compare the board character and receipt between the two first rows (sec:packed). -/
lemma eleven (h : FirstRow w true a u) (g : FirstRow w false b v) :
    Match a b (fun x y => Panel.test11 (face w false) (face w true) (u x) (v y)) := by
  refine check (Width.board.pair receipt) (by decide)
    (h.1.fst.pair h.2.2.2) (g.1.fst.pair g.2.2.2) ?_
  intro x y
  simp only [Panel.test11,Passage.disagree,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Compare the prompt and reply against the joint data (sec:packed). -/
lemma data (i : Side) (h : Joint a u) (g : FirstRow w i b v) :
    Match a b (fun x y => Panel.testD (face w i) (u x) (v y)) := by
  exact compare (query.pair reply) (by decide) (h.1.fst.pair h.2) (g.2.2.1.pair g.2.1)

/-- Compare the visible labels for the mirror test (sec:packed). -/
lemma reflect (i : Side) (h : Joint a u) (g : View b (fun y => (v y).1.2)) :
    Match a b (fun x y => Panel.testM (face w i) (u x) (v y)) := by
  refine check label le_rfl h.1 g ?_
  intro x y
  simp only [Panel.testM,mismatch,decide_eq_false_iff_not,not_not]
  rfl

#print axioms eleven
#print axioms data
#print axioms reflect
end MIPStar.GapFormal.ScalePrice.Encoding
