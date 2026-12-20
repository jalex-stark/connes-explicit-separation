import Connes.GapFormal.SlotStable

/-! costfirst.tex. A legitimate finite comparison on visible questions, including null cells. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- Produce the two visible questions at a seed (sec:intermediate). -/
def pair (s : Seed F) := (ask d false s,ask d true s)
/-- Distribution of visible pairs induced by the uniform seed (sec:intermediate). -/
def law := (U (Seed F)).map (pair d)
/-- Use any seed producing the prompt pair and a trivial test off support (sec:intermediate). -/
def visible (x y : Prompt F) : Test F :=
  if h : ∃ s, pair d s = (x,y) then actual r e c d h.choose else 0

/-- The visible comparison agrees with the test at every generating seed (sec:intermediate). -/
lemma visible_at (s : Seed F) :
    visible r e c d (ask d false s) (ask d true s) = actual r e c d s := by
  have h : ∃ t, pair d t = (ask d false s,ask d true s) := ⟨s,rfl⟩
  rw [visible,dif_pos h]
  exact stable r e c d _ _ (congrArg Prod.fst h.choose_spec) (congrArg Prod.snd h.choose_spec)

/-- Verify equality of the two visible answer summaries (sec:intermediate). -/
def cell (x y : Prompt F) (a b : Answer F) :=
  decide ((visible r e c d x y).1 a = (visible r e c d x y).2 b)

/-- One-slot game on the physical question and answer alphabets (sec:intermediate). -/
def game : Game (Prompt F) (Prompt F) (Answer F) (Answer F) where
  w x y := (law d).w (x,y)
  w_nonneg _ _ := (law d).pos _
  V := cell r e c d

/-- The visible verifier is a comparison game (sec:intermediate). -/
theorem comparison : Comparison (game r e c d) :=
  ⟨Triple F,inferInstance,(fun x y => (visible r e c d x y).1),
    (fun x y => (visible r e c d x y).2),fun _ _ _ _ => decide_eq_true_iff⟩

/-- Its question weights sum to one (sec:intermediate). -/
lemma total : (game r e c d).total = 1 := by
  have h := (law d).total
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Compute game expectation by averaging over the original seed (sec:intermediate). -/
theorem draw (v : Prompt F → Prompt F → ℝ) :
    avg (game r e c d) v =
    (U (Seed F)).E fun s => v (ask d false s) (ask d true s) := by
  have h : (law d).E (fun p => v p.1 p.2) = _ :=
    Draw.map_E (U (Seed F)) (pair d) (fun p => v p.1 p.2)
  simp only [avg,Game.μ,total,div_one]
  rw [Draw.E,Fintype.sum_prod_type] at h
  exact h

#print axioms visible_at
#print axioms comparison
#print axioms total
#print axioms draw
end MIPStar.GapFormal.ScalePrice.First.Slot
