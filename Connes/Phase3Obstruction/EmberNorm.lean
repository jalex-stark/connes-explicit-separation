import Connes.Phase3Obstruction.EmberCollect

/-! Cauchy–Schwarz converts the collected endpoint lengths into
the square root of the six-generator energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open RootSOS RootSOS.Witness Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp Finset
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 550000
set_option maxRecDepth 12000
variable {d : ℕ} (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)

private theorem scalar (w : Fin 6 → ℕ)
    (hw : w 0 = 53628377224 ∧ w 1 = 62750152872 ∧ w 2 = 72615167496 ∧
      w 3 = 55900394592 ∧ w 4 = 57781944952 ∧ w 5 = 64289999216) :
    24 * (∑ i, (w i : ℝ)^2) ≤ 738432000000^2 := by
  obtain ⟨a,b,c,e,f,g⟩ := hw
  have m (v : Fin 6 → ℝ) : ∑ i, v i =
      v 0 + (v 1 + (v 2 + (v 3 + (v 4 + v 5)))) := by
    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]
    rfl
  rw [m,a,b,c,e,f,g]
  norm_num

theorem lengthBound :
    (∑ k : Fin 6, (weight k : ℝ) * step X (U k)) ≤
      738432000000 * Real.sqrt (matrixCoordinateEnergy U X) := by
  have hE : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, energy, Nat.cast_ofNat]
    ring
  have m (i : Fin 6) : step X (U i) ^ 2 = q (bracket (U i).val X) := by
    have ht := ad_bracket X (U i)
    rw [ad_one] at ht
    rw [step,hs_sq,q_symm,ht]
  have p := matrixCoordinateEnergy_nonneg U X
  have t := sum_mul_sq_le_sq_mul_sq univ (fun k => (weight k:ℝ)) (fun k => step X (U k))
  simp only [m,hE] at t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt p]
  exact t.trans (by rw [← mul_assoc,mul_comm _ (24:ℝ)]
                    exact mul_le_mul_of_nonneg_right (scalar weight counts) p)

#print axioms lengthBound
end MIPStar.Connes.Phase3Obstruction.Ember
