import Connes.Phase3Obstruction.FlintChart

/-! The two uniform costs are deliberately kept separate. The first
equation has a quadratic slide and the second has just the digit fee. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid ConnesSeven AltPort Residue Finset Weighted
open Oriented (all arcSq)
open Compass (xFee yFee roll axis)
open Atlas (first second moments)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def digitPrice (j : F) :=
  4*((30*roll 1 1 0 0 1 j^2 + 2*37*(90/19)*roll 1 1 0 0 1 j+37^2) +
    240*Compass.slope 1 0 0 1 j^2+1800)

theorem digitMean : avg digitPrice ≤ 323000 := by
  have f (j : F) : roll 1 1 0 0 1 j =
      (-1/2)*(j.val:ℝ)^2+(19/2+2/19)*j.val+10 := by
    unfold roll Compass.slide Compass.bend Compass.step
    ring
  have g (j : F) : Compass.slope 1 0 0 1 j =
      0*(j.val:ℝ)^2+1*j.val+(-9-2/19) := by
    unfold Compass.slope Compass.bend Compass.step
    ring
  change avg (fun j => digitPrice j) ≤ 323000
  simp only [digitPrice,f,g]
  rw [avg_mul,avg_add,avg_add,avg_add,avg_add,avg_mul,avg_mul,avg_mul,avg_const,avg_const,
    (moments _ _ _).2,(moments _ _ _).1,(moments _ _ _).2]
  norm_num [Atlas.first,Atlas.second]

theorem arcMean : avg (fun i => arc i^2) = 30 := by
  simpa only [one_mul,add_zero,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),
    one_pow,mul_one] using Oriented.arcSq 1 0

theorem leftBound : all leftFee ≤ 323000 := by
  apply le_trans _ digitMean
  apply avg_mono
  intro j
  rw [avg_comm]
  have h (n : F) : avg (fun k => leftFee j k n^2) ≤
      2^2*((roll 1 1 0 0 1 j*arc n+Atlas.toll 0 1 0 (2/7))^2 +
        240*Compass.slope 1 0 0 1 j^2+60*1^2*arc n^2) := by
    simp only [leftFee,mul_pow,avg_mul]
    exact mul_le_mul_of_nonneg_left (Compass.costMean n j) (by norm_num)
  apply (avg_mono h).trans_eq
  simp only [avg_add,avg_mul,avg_const,arcSq,arcMean,digitPrice,Atlas.toll]
  ring

theorem rightBound : all (fun _ => rightFee) ≤ 36000 := by
  apply avg_le
  intro _
  rw [avg_comm]
  simp only [rightFee,mul_pow,avg_mul,Compass.axisMean,avg_add,arcSq,arcMean,axis,Atlas.toll]
  norm_num

#print axioms leftBound
#print axioms rightBound
end
end MIPStar.Connes.Phase3Obstruction.Flint
