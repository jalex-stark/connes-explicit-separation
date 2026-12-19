import Connes.Phase3Obstruction.NorthCost

/-! The centered digit difference and sum have zero mean. Keep their two coefficients separate in the variance estimate, using the identity from a rotation in two dimensions. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
open Atlas (Section Replica)
open Model (conjugateMul)
open Compass (roll axis)
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {a b v h o μ δ : ℝ}

open Compass (center)

open Compass (centerMoments translated slope advanceMoments)

theorem centered (n j : F) : avg (change b v h o μ δ n j) = 0 := by
  unfold change
  rw [avg_add,Compass.centered,avg_mul,avg_add,Compass.translated,centerMoments.1]
  ring

theorem variance (n j : F) :
    avg (fun k => change b v h o μ δ n j k ^ 2) ≤
      120 * (slope b v h o j ^ 2 + fee μ δ ^ 2) := by
  let u := fee μ δ
  let S := slope b v h o j
  let f (i : F) := center i ^ 2
  have h (k : F) : change b v h o μ δ n j k ^ 2 ≤
      2 * (S^2 + u^2) * (f k+f (k-n*j)) := by
    let a := center k
    let t := center (k-n*j)
    have e : change b v h o μ δ n j k =
        (if n.val ≤ 9 then (1:ℝ) else -1) * (S*(a-t)) + u*(a+t) := by
      unfold a t center change Compass.delta Compass.bank S u
      unfold center
      ring
    rw [e]
    change _ ≤ 2 * (S^2+u^2)*(a^2+t^2)
    split
    · linarith only [sq_nonneg ((S-u)*a+(S+u)*t)]
    · linarith only [sq_nonneg ((S+u)*a+(S-u)*t)]
  apply (avg_mono h).trans_eq
  rw [avg_mul,avg_add,Compass.translated]
  have e : avg f = 30 := centerMoments.2
  rw [e]
  unfold S u
  ring

theorem costMean (n j : F) :
    avg (fun k => xFee a b v h o μ δ n j k ^ 2) ≤
      (roll a b v h o j*arc n+toll v o μ δ)^2 +
        240*(slope b v h o j^2+fee μ δ^2)+60*a^2*arc n^2 := by
  let c := roll a b v h o j*arc n+toll v o μ δ
  let d := change b v h o μ δ n j
  have e (k : F) : xFee a b v h o μ δ n j k^2 ≤
      c^2+2*c*d k+2*c*a*Compass.advance n j k+2*d k^2+2*a^2*Compass.advance n j k^2 := by
    change (c+d k+a*Compass.advance n j k)^2 ≤ _
    linarith only [sq_nonneg (d k-a*Compass.advance n j k)]
  apply (avg_mono e).trans
  unfold d c
  rw [avg_add,avg_add,avg_add,avg_add,avg_const,avg_mul,centered,avg_mul,(advanceMoments n j).1,
    avg_mul,avg_mul]
  linarith only [variance (μ:=μ) (δ:=δ) (b:=b) (v:=v) (h:=h) (o:=o) n j,
    mul_le_mul_of_nonneg_left (advanceMoments n j).2 (sq_nonneg a)]

theorem axisMean (n : F) :
    avg (fun k => yFee b v h o μ δ n k^2) =
      (axis b v h o*arc n+toll v o μ δ)^2 + 30*(b*arc n+2*fee μ δ)^2 := by
  let c := axis b v h o*arc n+toll v o μ δ
  have e (k : F) : yFee b v h o μ δ n k^2 =
      c^2+2*c*(b*arc n+2*fee μ δ)*center k+(b*arc n+2*fee μ δ)^2*center k^2 := by unfold c yFee; ring
  simp only [e,avg_add,avg_mul,avg_const,centerMoments.1,centerMoments.2]
  unfold c
  ring

#print axioms costMean
#print axioms axisMean
end
end MIPStar.Connes.Phase3Obstruction.North
