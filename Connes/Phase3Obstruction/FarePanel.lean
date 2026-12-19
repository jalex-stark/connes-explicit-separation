import Connes.Phase3Obstruction.FareAverage

/-! Use a 4/3 Young factor on the seven nonflat panels and average
the quadratic cost over both the central and transverse digits. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open Model (Replica)
open Oriented (slope)
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 820000
noncomputable section
variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d}

theorem laneRate (u : Raw B D ε) (h : RateAt D X L (4/3) 16) (a b : Fin 5) (v : Replica D ε (B.H a) (B.H b)) (i j k n : Crown.Grid.F) :
    lane B a b i j k n X ≤
      (4/3*ε^2)*((copyCost n j k)^2+(copyCost n j (k+n*j))^2+2*copyY n^2)+64*L := by
  obtain ⟨p,q,r,t⟩ := copyBounds v (u.moveH a) (u.moveH b) n i j k
  have w : lane B a b i j k n X ≤ 4/3*(copyCost n j k*ε)^2 + 16*L +
      (4/3*(copyY n*ε)^2 + 16*L + (4/3*(copyCost n j (k+n*j)*ε)^2 + 16*L +
      (4/3*(copyY n*ε)^2 + 16*L))) := by
    rw [lane,LinearMap.sum_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
    exact add_le_add (h p) (add_le_add (h q) (add_le_add (h r) (h t)))
  exact w.trans_eq (by ring)

theorem digitRate (u : Raw B D ε) (h : RateAt D X L (4/3) 16) (a b : Fin 5) (v : Replica D ε (B.H a) (B.H b)) (i j n : Crown.Grid.F) :
    avg (fun k => lane B a b i j k n X) ≤
      (8/3*ε^2)*((copyX n j ^ 2 + 254^2*120*slope j^2) + copyY n ^ 2)+64*L := by
  have t := avg_mono (fun k => laneRate u h a b v i j k n)
  have e : avg (fun k => copyCost n j (k+n*j)^2) = avg (fun k => copyCost n j k^2) :=
    avg_equiv (Equiv.addRight (n*j)) (fun k => copyCost n j k^2)
  rw [avg_add,avg_mul,avg_const,avg_add,avg_const,avg_add,e] at t
  linarith only [t,mul_le_mul_of_nonneg_right (costMean n j) (sq_nonneg ε)]

theorem panelRate (u : Raw B D ε) (h : RateAt D X L (4/3) 16) (a b : Fin 5) (v : Replica D ε (B.H a) (B.H b)) :
    panel B a b X ≤ 8/3*ε^2*13302000000+64*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  have m (j : Crown.Grid.F) :
      avg (fun k => avg (fun n => lane B a b i j k n X)) ≤
        8/3*ε^2*polynomial j + 64*L := by
    rw [avg_comm]
    apply (avg_mono (digitRate u h a b v i j)).trans_eq
    rw [avg_add,avg_mul,avg_const,arcMean]
  apply (avg_mono m).trans
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left exactMean (by positivity)) le_rfl

#print axioms panelRate
end
end MIPStar.Connes.Phase3Obstruction.Fare
