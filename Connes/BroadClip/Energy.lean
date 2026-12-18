module

public import Connes.BroadClip.Support

@[expose] public section
/-! Product estimate for the energy of the pressed family. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {X T : CMatrix d}

theorem comm (A : CMatrix d) (ht : matrixOpNorm T ≤ 1) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (A*(T*X*T)-T*X*T*A)^2 ≤ 5*hsNorm (A*T-T*A)^2 + 5*hsNorm (A*X-X*A)^2 := by
  have hn : matrixOpNorm (T*X) ≤ 1 := by
    change ‖T*X‖ ≤ 1
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans hx)
  have h1 := (hsNorm_commutator_mul_le A T X).trans
    (add_le_add (mul_le_of_le_one_right (hsNorm_nonneg _) hx)
      (mul_le_of_le_one_left (hsNorm_nonneg _) ht))
  have h2 := (hsNorm_commutator_mul_le A (T*X) T).trans
    (add_le_add (mul_le_of_le_one_right (hsNorm_nonneg _) ht)
      (mul_le_of_le_one_left (hsNorm_nonneg _) hn))
  have h3 := pow_le_pow_left₀ (hsNorm_nonneg _) (h2.trans (add_le_add h1 le_rfl)) 2
  linarith only [h3,sq_nonneg (hsNorm (A*T-T*A)-2*hsNorm (A*X-X*A))]

theorem press_energy (U : Fin h → UnitaryMatrix d)
    (ht : 0 ≤ T) (hu : T ≤ 1) (hx : 0 ≤ X) (hv : X ≤ 1) :
    matrixCoordinateEnergy U (T*X*T) ≤
      5*matrixCoordinateEnergy U T + 5*matrixCoordinateEnergy U X := by
  have he := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      comm (U j).val (Aperture.order_norm ht hu) (Aperture.order_norm hx hv))
    (lazyMarkovWeight_nonneg h)
  simpa only [matrixCoordinateEnergy,Finset.sum_add_distrib,←Finset.mul_sum,
    mul_add,mul_left_comm (lazyMarkovWeight h) (5:ℝ)] using he

end
end MIPStar.Connes.BroadClip
