import Connes.GapFormal.RollBill

/-! costtranscript.tex prop:correction. Fixed-state transport to the prefix side. -/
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
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors A κ) (C : Projectors A ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Move the weighted comparison to the prefix side at a cost of root disagreement
(prop:correction). -/
theorem front (b : G → A → Prop) :
    √(bill D K Y (fun g a => tag (b g a))) ≤
      √(seqCost C K Y (fun g a => tag (b g a)))+√(wrong D C Y) := by
  let R := fun a => BridgeWalsh.select K (fun g => decide (b g a))
  have h := forward_frame D C Y (R:=R) (fun _ => choose_orth _ _) Y (Q:=1)
    ⟨conjTranspose_one,Matrix.one_mul _⟩ (by simp)
  rw [Matrix.one_mul,aligned_loss] at h
  have k : bill D K Y (fun g a => tag (b g a)) = HS.frame D Y R := by
    rw [bill,sum_comm]
    simp only [HS.frame,R,resolve_selected,tag,ite_mul,one_mul,zero_mul,decide_eq_true_eq]
  rw [k]
  refine h.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  rw [seqCost,sum_comm]
  refine sum_le_sum fun a _ => ?_
  have m := proj_left (orth D a) (Y*C.E a*R a)
  simpa only [← Matrix.mul_assoc,R,resolve_selected,tag,ite_mul,one_mul,zero_mul,
    decide_eq_true_eq] using m

#print axioms front
end MIPStar.GapFormal.ScalePrice.First.Stage
