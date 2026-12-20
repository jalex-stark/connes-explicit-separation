import Connes.GapFormal.PointSeparate

/-! costrest.tex. Pointwise retained penalty and its expectation.
The loss in the trace-square is exactly the pinching energy. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {T : Op ι} (a : 0 ≤ T) (X : Op ι)

omit [Nonempty F] in
/-- Compute the trace of a single pinching defect (sec:inspect). -/
lemma local_defect (P : Projectors F ι) (b : 0 ≤ X) :
    tr (defectOp P X) = tr (X*X)-tr (X*pinch P X) := by
  rw [defectOp,tr_sub,pinch_total,Ramp.mass_pinched b,pow_two]

omit [Nonempty F] in
/-- Separate the pinched reward into its mean and defect terms (sec:inspect). -/
lemma local_after (P : Projectors F ι) (b : 0 ≤ X) :
    tr ((1-T)*(pinch P X*pinch P X)) = tr (X*pinch P X) -
      tr (T*pinch P (X*X)) + tr (T*defectOp P X) := by
  rw [defectOp,Matrix.mul_sub,tr_sub,Matrix.sub_mul,Matrix.one_mul,tr_sub,
    ← pow_two,← pow_two,Ramp.mass_pinched b]
  ring

/-- Move the mean pinching inside a trace pairing (sec:inspect). -/
lemma pinched_mean (T : Op ι) :
    readings S (fun P => tr (T * pinch P X)) = tr (T * D S X) := by
  simp only [readings,D,← m_left,mixed_trace]

/-- Keep the saved shortfall in the estimate for reward lost under pinching (sec:inspect). -/
lemma loss_after (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) - after S T X ≤
      (1-keep)*energy S X - energyPair S T (X*X) + saved S a (X*X) := by
  have h (P : Projectors F ι) := defect_pay a P b.posSemidef.isHermitian.eq
  simp_rw [local_defect X _ b] at h
  have k := readings_mono S h
  have d := pinched_mean S X X
  have f := pinched_mean S (X*X) T
  simp only [readings,Draw.sub,Draw.scale,Draw.const] at k d f
  rw [d] at k
  simp only [after,saved,readings,local_after X _ b,Draw.add,Draw.sub]
  simp only [energyPair,energy,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,tr_sub]
  linarith only [k,d,f]

#print axioms loss_after
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
