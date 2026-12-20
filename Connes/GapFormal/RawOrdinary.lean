import Connes.GapFormal.RawPrivate
import Connes.GapFormal.RawReview

/-! costfirst.tex. The full report batch is the opposite player's ordinary measurement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Fault
variable [DecidableEq F] (S H : Scan F ι) (s : Slots e L T)
  (Q : L → Projectors B ι) (f : L → T → B → F)

omit [Field F] in
/-- Sum report agreement over scalar readouts of the report (sec:intermediate). -/
lemma agree (P : Projectors F ι) (R : Projectors B ι) (y : B → F) :
    ∑ b, P.E (y b)*R.E b = ∑ a, P.E a * (HS.coarse R y).E a := by
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_ite,Matrix.mul_zero,sum_ite_eq,mem_univ,if_true]

/-- Compute slot failure using the readout of the full report (sec:intermediate). -/
lemma slot (w : L) (i : T) (l : Line F) :
    ∑ b, term (firstP S (s.atPt w)) Prod.fst (Q w) (f w) b (i,l) =
    1 - ∑ a, (S.P (s.atPt w i) l).E a * (HS.coarse (Q w) (f w i)).E a := by
  simp only [term,wrong,Fault.right,firstP,Matrix.sub_mul,Matrix.one_mul,sum_sub_distrib,
    (Q w).sum]
  rw [agree]

/-- Agreement operator between the point mean and a slot measurement (sec:intermediate). -/
def slotScore (x : Point F) (P : Projectors F ι) := ∑ a, (S.M x).E a * P.E a

/-- Write loss on a raw line as one minus average slot agreement (sec:intermediate). -/
lemma loss_score (w : L) :
    loss S (s.atPt w) (Q w) (f w) =
      1 - mix (Par).w (fun i => slotScore S (s.atPt w i) (HS.coarse (Q w) (f w i))) := by
  rw [loss,penalty,mix_sum,hidden,m_bind]
  simp only [m_map,slot,m_sub,m_const]
  simp only [slotScore,Scan.M,Leakage.avg,m_sum,m_right]

/-- Mean full report failure equals ordinary point failure (sec:intermediate). -/
theorem ordinary_eq (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i)) :
    mix (Lns).w (fun w => loss S (s.atPt w) (Q w) (f w)) = ordinary S H := by
  simp only [loss_score,m_sub,m_const,← k]
  rw [Review.across s (G:=fun x l => slotScore S x (H.P x l))]
  simp only [slotScore,m_sum,m_left,ordinary,valueOp,primary,Scan.M,Leakage.avg,g]

#print axioms ordinary_eq
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
