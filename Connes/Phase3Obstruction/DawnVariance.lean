import Connes.Phase3Obstruction.DawnMoments
import Connes.Phase3Obstruction.DawnReplica

/-! Bound the central shift by the exact two-point variance of
one wrap variable. Use the joint average of the remaining walk
from DawnMoments. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort FiveSharp Finset Hinge
open Compass (advance advanceMoments)
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
variable {a b v h o μ δ : ℝ}

theorem centered (n j : F) : avg (delta b v h o n j) = 0 := by
  unfold delta
  rw [avg_mul,avg_sub,Compass.translated,sub_self,mul_zero]

theorem variance (u : F) :
    avg (fun k => ((k.val:ℝ)-(k-u).val)^2) ≤ 90 := by
  let r : ℝ := u.val
  have p : r*(19-r) ≤ 90 := by
    have m : ∀ t : F, (t.val:ℤ)*(19-(t.val:ℤ)) ≤ 90 := by decide
    unfold r
    exact_mod_cast m u
  have e (k : F) : ((k.val:ℝ)-(k-u).val)^2 =
      (2*r-19)*((k.val:ℝ)-(k-u).val) + r*(19-r) := by
    have z : ∀ i j : F, i.val=(i-j).val+j.val ∨ i.val+19=(i-j).val+j.val := by decide
    rcases z k u with w | w
    · have h : (k.val:ℝ) = (k-u).val + r := by unfold r;exact_mod_cast w
      rw [h];ring
    · have h : (k.val:ℝ)+19 = (k-u).val + r := by unfold r;exact_mod_cast w
      rw [show (k.val:ℝ) = (k-u).val + r - 19 by linarith only [h]]
      ring
  simp only [e,avg_add,avg_mul,avg_sub,avg_const,Compass.translated u (fun k => (k.val:ℝ))]
  linarith only [p]

theorem delta2 (n j : F) : avg (fun k => delta b v h o n j k ^ 2) ≤ 90 * slope b v h o j ^ 2 := by
  have m (k : F) : delta b v h o n j k ^ 2 = slope b v h o j^2 * ((k.val:ℝ)-(k-n*j).val)^2 := by
    unfold delta bank
    split <;> ring
  simp only [m,avg_mul]
  linarith only [mul_le_mul_of_nonneg_left (variance (n*j)) (sq_nonneg (slope b v h o j))]

theorem costMean (n j : F) :
    avg (fun k => fee a b v h o μ δ n j k ^ 2) ≤
      (roll a b v h o j*arc n+toll v o μ δ)^2 +
        225/2*slope b v h o j^2+5*a^2*avg (fun k => advance n j k^2) := by
  let c := roll a b v h o j*arc n+toll v o μ δ
  let d := delta b v h o n j
  have e (k : F) : fee a b v h o μ δ n j k^2 ≤
      c^2+2*c*d k+2*c*a*advance n j k+5/4*d k^2+5*a^2*advance n j k^2 := by
    change (c+d k+a*advance n j k)^2 ≤ _
    linarith only [sq_nonneg (d k-4*a*advance n j k)]
  apply (avg_mono e).trans
  unfold d c
  rw [avg_add,avg_add,avg_add,avg_add,avg_const,avg_mul,centered,avg_mul,(advanceMoments n j).1,
    avg_mul,avg_mul]
  linarith only [delta2 (b:=b) (v:=v) (h:=h) (o:=o) n j]

theorem arcMean : avg arc = 90/19 := by
  have u : ∑ i, arc i = 90 := by unfold arc;norm_cast
  rw [Crown.Grid.avg_eq,u]
  norm_num

#print axioms variance
#print axioms costMean
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
