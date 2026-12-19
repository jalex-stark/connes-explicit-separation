import Connes.Phase3Obstruction.NorthMoments

/-! Combine the two digit variances before applying the exact polynomial average. -/
namespace MIPStar.Connes.Phase3Obstruction.North
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel Finset Hinge
open Compass (axis roll slope)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
variable {d : ℕ} {D X : CMatrix d} {B : Base d} {a b v h o μ δ L : ℝ}
variable {r s : Fin 5} (f : Fare.RateAt D X L (11/10) 44)
  (p : Replica D (B.H r) (B.H s) a b v h o μ δ) (dx : disp (B.H r) D ≤ μ) (dy : disp (B.H s) D ≤ μ)

variable (ox : WeightedNear D o ((B.H r)^19) 1)
include f p dx dy ox

theorem laneRate (i j k n : F) :
    lane B r s i j k n X ≤
      11/10*(xFee a b v h o μ δ n j k^2+xFee a b v h o μ δ n j (k+n*j)^2+
        2*yFee b v h o μ δ n k^2)+176*L := by
  obtain ⟨g₁,g₂,g₃,g₄⟩ := copyBounds p dx dy ox n i j k
  rw [lane,LinearMap.sum_apply]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
  exact (add_le_add (f g₁) (add_le_add (f g₂) (add_le_add (f g₃) (f g₄)))).trans_eq (by ring)

theorem digitRate (i j n : F) :
    avg (fun k => lane B r s i j k n X) ≤
      11/5*(((roll a b v h o j*arc n+toll v o μ δ)^2 + 240*(Compass.slope b v h o j^2+fee μ δ^2)+60*a^2*arc n^2) +
        ((axis b v h o*arc n+toll v o μ δ)^2+30*(b*arc n+2*fee μ δ)^2))+176*L := by
  have t := avg_mono (fun k => laneRate f p dx dy ox i j k n)
  have e : avg (fun k => xFee a b v h o μ δ n j (k+n*j)^2) = avg (fun k => xFee a b v h o μ δ n j k^2) :=
    avg_equiv (Equiv.addRight (n*j)) (fun k => xFee a b v h o μ δ n j k^2)
  rw [avg_add,avg_mul,avg_const,avg_add,avg_mul,avg_add,e,axisMean] at t
  linarith only [t,costMean (a:=a) (b:=b) (v:=v) (h:=h) (o:=o) (μ:=μ) (δ:=δ) n j]

theorem panelRate : panel B r s X ≤ 11/5*charge a b v h o μ δ+176*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  have m (j : F) :
      avg (fun k => avg (fun n => lane B r s i j k n X)) ≤
        11/5*value a b v h o μ δ j+176*L := by
    rw [avg_comm]
    apply (avg_mono (digitRate f p dx dy ox i j)).trans_eq
    have ar : avg (fun i => arc i^2)=30 := by
      simpa only [one_mul,add_zero,zero_mul,mul_zero,zero_pow (by decide : (2:ℕ)≠0),
        one_pow,mul_one] using Oriented.arcSq 1 0
    unfold value
    simp only [avg_add,avg_mul,avg_const,Oriented.arcSq,ar]
    ring
  apply (avg_mono m).trans_eq
  rw [avg_add,avg_mul,avg_const,exactMean]

#print axioms panelRate
end
end MIPStar.Connes.Phase3Obstruction.North
