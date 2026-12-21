import Connes.Phase3Obstruction.CompassVariance

/-! Integrate the centered variances with the basic slide variance of AtlasAverage. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

open Finset Hinge
open Oriented (arcSq)
variable {μ δ : ℝ}

open Atlas (toll)

def xFee (a b v h o μ δ : ℝ) (n j k : F) :=
  roll a b v h o j*arc n+toll v o μ δ+delta b v h o n j k+a*advance n j k
def yFee (b v h o μ δ : ℝ) (n k : F) :=
  (axis b v h o+b*center k)*arc n+toll v o μ δ

theorem centered (n j : F) : avg (delta b v h o n j) = 0 := by
  have t : avg (fun k => bank b v h o j (k-n*j)) = avg (bank b v h o j) := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using
      avg_equiv (Equiv.addRight (-(n*j))) (bank b v h o j)
  unfold delta
  rw [avg_mul,avg_sub,t,sub_self,mul_zero]

theorem delta2 (n j : F) : avg (fun k => delta b v h o n j k ^ 2) ≤ 120 * slope b v h o j ^ 2 := by
  let f (k : F) := ((k.val:ℝ)-9)^2
  have g : avg f = 30 := by
    have a : ∑ i : F, (i.val:ℝ) = 171 := by norm_cast
    have b : ∑ i : F, (i.val:ℝ)^2 = 2109 := by norm_cast
    have e (i : F) : f i = (i.val:ℝ)^2 - 18*i.val + 81 := by unfold f; ring
    simp only [Crown.Grid.avg_eq,e,sum_add_distrib,sum_sub_distrib,← mul_sum,a,b,
      sum_const,card_univ,show Fintype.card F=19 by decide,nsmul_eq_mul]
    norm_num
  have w : avg (fun k => f (k-n*j)) = avg f := by
    apply Eq.trans _ (avg_equiv (Equiv.addRight (-(n*j))) f)
    exact avg_congr (fun k => congrArg f (sub_eq_add_neg k (n*j)))
  have m (k : F) : delta b v h o n j k ^ 2 ≤ 2*slope b v h o j^2 * (f k + f (k-n*j)) := by
    have t : delta b v h o n j k ^ 2 = slope b v h o j^2 * ((k.val:ℝ)-(k-n*j).val)^2 := by
      unfold delta bank
      split <;> ring
    rw [t,mul_comm 2 (slope b v h o j^2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold f
    linarith only [sq_nonneg ((k.val:ℝ)+(k-n*j).val-18)]
  apply (avg_mono m).trans_eq
  rw [avg_mul,avg_add,w,g]
  ring

theorem costMean (n j : F) :
    avg (fun k => xFee a b v h o μ δ n j k ^ 2) ≤
      (roll a b v h o j*arc n+toll v o μ δ)^2 +
        240*slope b v h o j^2+60*a^2*arc n^2 := by
  let c := roll a b v h o j*arc n+toll v o μ δ
  let d := delta b v h o n j
  have e (k : F) : xFee a b v h o μ δ n j k^2 ≤
      c^2+2*c*d k+2*c*a*advance n j k+2*d k^2+2*a^2*advance n j k^2 := by
    change (c+d k+a*advance n j k)^2 ≤ _
    linarith only [sq_nonneg (d k-a*advance n j k)]
  apply (avg_mono e).trans
  unfold d c
  rw [avg_add,avg_add,avg_add,avg_add,avg_const,avg_mul,centered,avg_mul,(advanceMoments n j).1,
    avg_mul,avg_mul]
  linarith only [delta2 (b:=b) (v:=v) (h:=h) (o:=o) n j,
    mul_le_mul_of_nonneg_left (advanceMoments n j).2 (sq_nonneg a)]

theorem axisMean (n : F) :
    avg (fun k => yFee b v h o μ δ n k^2) =
      (axis b v h o*arc n+toll v o μ δ)^2 + 30*b^2*arc n^2 := by
  let c := axis b v h o*arc n+toll v o μ δ
  have e (k : F) : yFee b v h o μ δ n k^2 =
      c^2+2*c*b*arc n*center k+(b*arc n)^2*center k^2 := by unfold c yFee; ring
  simp only [e,avg_add,avg_mul,avg_const,centerMoments.1,centerMoments.2]
  unfold c
  ring

#print axioms costMean
#print axioms axisMean
end
end MIPStar.Connes.Phase3Obstruction.Compass
