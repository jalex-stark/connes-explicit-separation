import Connes.Phase3Obstruction.SolarLength

/-! Sum the squared endpoint bounds with the original certificate
weights and collect each coordinate. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open RootSOS RootSOS.Witness Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp Finset Weighted
open Accel (coef coef_pos)
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)

def span (p : Site) := step X (endpoints U p).1 + step X (endpoints U p).2

theorem site (h : cert.Rows) (p : Site) :
    1211873520*(coef p*span U X p ^2) ≤
      ∑ k : Fin 6, ((cert.weight p.1 p.2 * (names p.1 p.2).length *
          uses k (names p.1 p.2):ℕ):ℝ) * step X (U k)^2 := by
  rcases h.link p.1 p.2 |>.valid with hz | hp
  · simp [coef,RootSOS.Witness.weight,coeff,hz]
  simp only [coef,span,endpoints,hp,names,Nat.cast_mul,←mul_assoc]
  rw [show ∀ a b : ℝ, 1211873520*(a / 1211873520)*b = a*b from fun a b => by ring]
  simp only [mul_assoc,←mul_sum]
  exact mul_le_mul_of_nonneg_left (square U X _ _) (by positivity)

theorem joint :
    1211873520*(∑ p : Site, coef p*span U X p ^2) ≤
      ∑ k : Fin 6, (weight k:ℝ) * step X (U k)^2 := by
  rw [mul_sum]
  apply (sum_le_sum (s:=univ) fun p _ => site U X rowsChecked p).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←sum_mul,Fintype.sum_prod_type,weight,Nat.cast_sum]
  simp only [Nat.cast_sum]

private theorem limit (w : Fin 6 → ℕ)
    (hw : w 0 = 7993290104 ∧ w 1 = 7727788424 ∧ w 2 = 7993002440 ∧
      w 3 = 7528604344 ∧ w 4 = 7727289528 ∧ w 5 = 7528393112) (k : Fin 6) :
    (w k:ℝ) ≤ 8000000000 := by
  obtain ⟨a,b,c,d,e,f⟩ := hw
  fin_cases k
  · change (w 0:ℝ) ≤ _
    rw [a]
    norm_num
  · change (w 1:ℝ) ≤ _
    rw [b]
    norm_num
  · change (w 2:ℝ) ≤ _
    rw [c]
    norm_num
  · change (w 3:ℝ) ≤ _
    rw [d]
    norm_num
  · change (w 4:ℝ) ≤ _
    rw [e]
    norm_num
  · change (w 5:ℝ) ≤ _
    rw [f]
    norm_num

theorem meanSquare :
    (∑ p : Site, coef p*span U X p ^2) ≤ 159*matrixCoordinateEnergy U X := by
  have v := (joint U X).trans (sum_le_sum (s:=univ) fun k _ =>
    mul_le_mul_of_nonneg_right (limit weight counts k) (sq_nonneg (step X (U k))))
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, energy, Nat.cast_ofNat]
    ring
  have m (i : Fin 6) : step X (U i) ^ 2 = q (bracket (U i).val X) := by
    have ht := ad_bracket X (U i)
    rw [ad_one] at ht
    rw [step,hs_sq,q_symm,ht]
  simp only [m,←mul_sum,hE] at v
  linarith only [v,matrixCoordinateEnergy_nonneg U X]

#print axioms meanSquare
end
end MIPStar.Connes.Phase3Obstruction.Solar
