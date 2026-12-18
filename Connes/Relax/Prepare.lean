module

public import Connes.Relax.Locate

@[expose] public section
/-! The completion from Move.Widen at the coarser tolerances. Enlarging the domain
by zero columns has no extra cost in the intertwining estimate. -/
namespace MIPStar.Connes.Relax

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d m h : ℕ}

theorem widen_range (Y : Matrix (Fin m) (Fin d) ℂ) :
    (Y * (inclusion d)ᴴ) * (Y * (inclusion d)ᴴ)ᴴ = Y * Yᴴ := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Y,
    inclusion_iso,Matrix.mul_one]

theorem widen_pi {Y : Matrix (Fin m) (Fin d) ℂ} (hy : IsStarProjection (Yᴴ * Y)) :
    IsStarProjection ((Y * (inclusion d)ᴴ)ᴴ * (Y * (inclusion d)ᴴ)) := by
  let V := Y * (inclusion d)ᴴ
  have h0 : IsStarProjection (Vᴴᴴ * Vᴴ) := by
    rw [conjTranspose_conjTranspose,widen_range]
    exact matrixPartialIsometry_final_projection hy
  simpa only [conjTranspose_conjTranspose] using matrixPartialIsometry_final_projection h0

theorem widen_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (Y : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r (fun i => pad d (U i)) W (Y * (inclusion d)ᴴ) =
    matrixIntertwiningEnergy r U W Y := by
  unfold matrixIntertwiningEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc Y _,pad_left,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,
    rectHSNorm_mul_frame_adjoint _ (inclusion_iso _)]

theorem pad_append (U : Fin h → UnitaryMatrix d) :
    Fin.append (fun i => pad d (U i)) (fun i => pad d (U i)) =
    fun j => pad d (Fin.append U U j) := by
  refine funext (Fin.addCases (fun _ => ?_) fun _ => ?_) <;>
    simp only [Fin.append_left,Fin.append_right]

end
end MIPStar.Connes.Relax
