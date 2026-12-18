module

public import Connes.Stack.Column
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §§4–5. The two signed errors agree. Splitting the adjoint
column by the reducing block projections preserves the energy exactly. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

theorem inverse_norm (r : ℕ) (u : UnitaryMatrix d) (v : UnitaryMatrix m)
    (X : Matrix (Fin m) (Fin d) ℂ) :
    rectHSNorm r ((v⁻¹).val * X - X * (u⁻¹).val) =
      rectHSNorm r (v.val * X - X * u.val) := by
  have hv : (v⁻¹).val * v.val = 1 := v.prop.1
  have hu : u.val * (u⁻¹).val = 1 := u.prop.2
  have he : (v⁻¹).val * X - X * (u⁻¹).val =
      (v⁻¹).val * (X * u.val - v.val * X) * (u⁻¹).val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (v⁻¹).val v.val, hv,
      Matrix.one_mul, Matrix.mul_assoc (v⁻¹).val, Matrix.mul_assoc X, hu, Matrix.mul_one]
  rw [he, rectHSNorm_two_unitaries, rectHSNorm_sub_comm]

theorem energy_inv (r : ℕ) (U : Fin h → UnitaryMatrix d) (v : Fin h → UnitaryMatrix m)
    (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r (fun j => (U j)⁻¹) (fun j => (v j)⁻¹) X =
      matrixIntertwiningEnergy r U v X := by
  simp only [matrixIntertwiningEnergy, inverse_norm]

theorem energy_adjoint (r : ℕ) (U : Fin h → UnitaryMatrix d) (v : Fin h → UnitaryMatrix m)
    (X : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r v U Xᴴ = matrixIntertwiningEnergy r U v X := by
  unfold matrixIntertwiningEnergy
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← rectHSNorm_conjTranspose, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, rectHSNorm_sub_comm]
  exact congrArg (fun z => z^2) (inverse_norm r (U j) (v j) X)

theorem norm_partition (r : ℕ) (E : Fin n → CMatrix m)
    (hE : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1)
    (X : Matrix (Fin d) (Fin m) ℂ) :
    (∑ i, rectHSNorm r (X * E i)^2) = rectHSNorm r X^2 := by
  have hg (i : Fin n) : (X * E i) * (X * E i)ᴴ = X * E i * Xᴴ := by
    rw [conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (E i) (E i), (hE i).isIdempotentElem.eq,
      Matrix.mul_assoc]
  simp_rw [← matrixTraceReal_finalGram, hg]
  rw [← matrixTraceReal_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hs, Matrix.mul_one]

theorem pieces_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (v : Fin h → UnitaryMatrix m)
    (T : Matrix (Fin m) (Fin d) ℂ) (E : Fin n → CMatrix m)
    (hE : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1)
    (hv : ∀ i j, Commute (E i) (v j).val) :
    (∑ i, matrixIntertwiningEnergy r v U (Tᴴ * E i)) = matrixIntertwiningEnergy r U v T := by
  rw [← energy_adjoint r U v T]
  have he (i : Fin n) (j : Fin h) :
      (U j).val * (Tᴴ * E i) - (Tᴴ * E i) * (v j).val =
        ((U j).val * Tᴴ - Tᴴ * (v j).val) * E i := by
    simp only [Matrix.sub_mul, Matrix.mul_assoc, (hv i j).eq]
  simp only [matrixIntertwiningEnergy, he, ← mul_sum]
  rw [sum_comm]
  simp_rw [norm_partition r E hE hs]

#print axioms energy_inv
#print axioms pieces_energy

end MIPStar.Connes.Stack
