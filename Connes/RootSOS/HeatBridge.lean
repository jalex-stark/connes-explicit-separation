import Connes.RootSOS.Gap
import GaoYuZhi.Interface

/-! KAZHDAN.md §2 and FINITE2 §2. The normalized trace, lazy average and
commutator energy in the six-shear certificate agree with the ALT port. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT AltPort Matrix
open scoped Matrix.Norms.L2Operator

variable {d h : ℕ}

theorem port_hs_sq (X : CMatrix d) : hsNorm X ^ 2 = q X := by
  rw [hsNorm_sq, q, tr, trace_gram_re, Fintype.card_fin]

theorem port_energy (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixCoordinateEnergy U X = energy (fun i => (U i).val) X := by
  simp only [matrixCoordinateEnergy, lazyMarkovWeight, port_hs_sq, energy, bracket,
    div_eq_mul_inv]
  rw [mul_comm]

theorem port_markov (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixLazyMarkov U X = markov U X := by
  have sm (r : ℝ) (Y : CMatrix d) : (r : ℂ) • Y = r • Y := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  simp only [matrixLazyMarkov_apply, sm, markov, symmStep, lazyMarkovWeight,
    matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
    conjTranspose_conjTranspose]

#print axioms port_hs_sq
#print axioms port_energy
#print axioms port_markov

end MIPStar.Connes.RootSOS
