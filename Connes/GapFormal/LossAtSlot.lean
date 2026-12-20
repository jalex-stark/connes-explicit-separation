import Connes.GapFormal.TransportMean

/-! Dinur/paper/costweighted.tex eq:bothC. Rewrite the batch
agreement in terms of the primary mean and one remote output. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (S : Scan F ι) (f : Fin 12 → Point F)
  (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Restrict a full report to the specified slot (eq:bothC). -/
def slotView (i : Fin 12) := HS.coarse Q (fun b => b i)

/-- Express report agreement as a sum over the fine letters (eq:bothC). -/
lemma agree (P : Projectors F ι) (i : Fin 12) (j : FunctionSet F) :
    ∑ b, (HS.coarse P j).E (b i)*Q.E b =
    ∑ a, P.E a * (slotView Q i).E (j a) := by
  simp only [slotView,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,
    Matrix.sum_mul,Matrix.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : j a = b i <;> simp [h,eq_comm]

/-- Express the hidden slot error as one minus the agreement (eq:bothC). -/
lemma on_slot (i : Fin 12) (w : Line F) :
    ∑ b, err (S.firstP f k) Prod.fst Q b (i,w) =
    1 - ∑ a, (S.P (f i) w).E a * (slotView Q i).E (k i a) := by
  simp only [err,wrong,Leakage.right,Function.comp_apply,Scan.firstP,Matrix.sub_mul,Matrix.one_mul,
    sum_sub_distrib,Q.sum,agree Q]

/-- Agreement of a mean point measurement with a hashed report (eq:bothC). -/
def score (x : Point F) (j : FunctionSet F) (V : Projectors Seven ι) :=
  ∑ a, (S.M x).E a * V.E (j a)

/-- Batch loss equals one minus mean agreement over the slots (eq:bothC). -/
lemma loss_as_score :
    S.loss f k Q = 1 - mix (U₁₂).w (fun i => score S (f i) (k i) (slotView Q i)) := by
  rw [Scan.loss,penalty,mix_sum,Scan.hidden,m_bind]
  simp only [m_map,on_slot,m_sub,m_const]
  simp only [score,Scan.M,Leakage.avg,m_sum,m_right]

#print axioms agree
#print axioms loss_as_score
end Channel
end MIPStar.GapFormal.ScalePrice
