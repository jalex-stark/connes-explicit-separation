import Connes.GapFormal.RollScalar

/-! costtranscript.tex prop:correction. All 153 inspections on a fixed state. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))
variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)
namespace Rules
variable (s : Rules F G) (j : Step)

/-- Mean disagreement at a uniformly chosen stage (prop:correction). -/
def openError := (Draw.uniform Step).E (s.mismatch D C Y)

omit [Fintype G] in
/-- The average opened disagreement is nonnegative (prop:correction). -/
lemma open_nn : 0 ≤ s.openError D C Y :=
  Draw.nn _ (s.mismatch_nn D C Y)

/-- eq:transcript for the first compression, with upward rounding in both squared costs. -/
theorem correction (q : Fintype.card F = 2^18) :
    s.firstError D K Y ≤ 5/3*(s.finalError D K Y+192*s.openError D C Y) := by
  have a := s.start_le D K Y
  have b := s.loop_le D K Y
  rw [s.base_eq] at a b
  refine roll_up (sum_nonneg fun j _ => mean_nn _ _ _ fun _ _ _ => tag_nn _)
    (s.open_nn D C Y) (s.final_nn D K Y) a ?_
  have h := sum_stages (fun j => mean D K Y (s.winEdge j))
    (fun j => mean D K Y (s.due j)) (s.mismatch D C Y)
    (fun j => mean_nn _ _ _ (s.due_nn j)) (s.mismatch_nn D C Y)
    (fun j => s.per_stage D C K Y j q)
  exact h.trans (add_le_add_right (sqrt_le_sqrt b) _)

#print axioms correction
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
