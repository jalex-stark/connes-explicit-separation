import Connes.GapFormal.RollBump

/-! costtranscript.tex. Integrated costs and feedback on the common vector. -/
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

/-- Expected total of terminal and correcting edge costs (sec:sums). -/
def base := mean D K Y s.track
/-- Mean error of the initial claim (sec:sums). -/
def firstError := mean D K Y (s.broken 0)
/-- Mean error of the terminal claim (sec:sums). -/
def finalError := mean D K Y (s.broken (Fin.last 153))

/-- The total expected cost is nonnegative (sec:sums). -/
lemma base_nn : 0 ≤ s.base D K Y := mean_nn _ _ _ fun z g a => s.track_nn g z a
/-- Initial claim error is nonnegative (sec:sums). -/
lemma first_nn : 0 ≤ s.firstError D K Y := mean_nn _ _ _ fun _ _ _ => tag_nn _
/-- Terminal claim error is nonnegative (sec:sums). -/
lemma final_nn : 0 ≤ s.finalError D K Y := mean_nn _ _ _ fun _ _ _ => tag_nn _

/-- Separate terminal error from the sum of stage errors (sec:sums). -/
lemma base_eq :
    s.base D K Y = s.finalError D K Y+∑ j, mean D K Y (s.winEdge j) := by
  unfold base finalError track
  rw [mean_add,mean_sum D K Y (s.winEdge)]

/-- The total cost covers the flagged labels up to the degree drop allowance (sec:sums). -/
theorem flags :
    991/1000*mean D K Y s.flagged ≤ s.base D K Y := by
  have h := mean_le D K Y (u:=s.flagged) (w:=fun z g a => s.track z g a+s.lost z g a)
    (fun z g a => s.insured g z a (s.cover_high g z a))
  rw [mean_add] at h
  unfold base
  linarith only [h,s.drop_bound D K Y]

/-- The total cost covers initial error up to the degree drop allowance (sec:sums). -/
theorem start_le :
    991/1000*s.firstError D K Y ≤ s.base D K Y := by
  have h := mean_le D K Y (u:=s.broken 0) (w:=fun z g a => s.track z g a+s.lost z g a)
    (fun z g a => s.insured g z a (s.cover_first g z a))
  rw [mean_add] at h
  unfold firstError
  change mean D K Y (s.broken 0) ≤ s.base D K Y + _ at h
  linarith only [h,s.drop_bound D K Y,s.flags D K Y]

/-- Bound all charges fed back into the stage estimates by a fraction of total cost (sec:sums). -/
theorem loop_le :
    ∑ j, mean D K Y (s.due j) ≤ (218/1000)^2*s.base D K Y := by
  have h := mean_le D K Y (u:=fun z g a => ∑ j, s.due j z g a)
    (w:=fun z g a => 10557/262144*s.track z g a+1771/262144*s.flagged z g a)
    (fun z g a => s.paid g z a)
  rw [mean_sum D K Y s.due,mean_add,mean_mul,mean_mul] at h
  change _ ≤ 10557/262144*s.base D K Y+_ at h
  linarith only [h,s.flags D K Y,s.base_nn D K Y]

#print axioms base_eq
#print axioms start_le
#print axioms loop_le
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
