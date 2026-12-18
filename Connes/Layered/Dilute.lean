module

public import Connes.GyzInterface
public import Connes.Pulse.Profile
public import Connes.Refine.Variance

/-!
# Transfer from the stronger channel into the seed estimates

Append an equal number of identity operators four times. The coordinate
energy is divided by sixteen, and the stronger displacement coefficient
256 becomes 1024. The channel itself is unchanged. The resulting seed
for the original tuple has the same variance and a stronger obstruction.
-/

@[expose] public section
namespace MIPStar.Connes.Layered

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero h] {U : Fin h → UnitaryMatrix d} {β γ ν : ℝ}
variable {c : Channel U β}

noncomputable def half (U : Fin h → UnitaryMatrix d) := Fin.append U (fun _ : Fin h => 1)
noncomputable def dilute (U : Fin h → UnitaryMatrix d) := half (half (half (half U)))

theorem half_energy (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixCoordinateEnergy (half U) X = matrixCoordinateEnergy U X / 2 := by
  have h0 : matrixCoordinateEnergy (fun _ : Fin h => (1 : UnitaryMatrix d)) X = 0 := by
    simp [matrixCoordinateEnergy,hsNorm_zero]
  rw [half,matrixCoordinateEnergy_append,h0]
  ring

theorem energy (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixCoordinateEnergy (dilute U) X = matrixCoordinateEnergy U X / 16 := by
  rw [dilute,half_energy,half_energy,half_energy,half_energy]
  ring

theorem defect (a : Pulse.Profile c) :
    FiniteUCPDefectControl (dilute U) c.F Cover.kappa β := by
  refine ⟨a.sharp.beta_nonneg,?_,?_⟩
  · intro X hx
    have he := a.sharp.distance X hx
    have hk : (Real.sqrt ((1/2 : ℝ)^16))⁻¹ = 256 := by
      rw [show (1/2 : ℝ)^16 = (1/256)^2 by norm_num,Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hk] at he
    rw [Refine.gap_inverse,energy,Real.sqrt_div (matrixCoordinateEnergy_nonneg _ _),
      show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    linarith only [he]
  intro X hx
  refine (Real.sqrt_le_sqrt ?_).trans (a.sharp.energy X hx)
  rw [energy]
  linarith only [matrixCoordinateEnergy_nonneg U (c.F X)]

noncomputable def channel (a : Pulse.Profile c) : Channel (dilute U) β :=
  ⟨c.F,c.T,c.pairing,c.unital,c.unital',c.trace,c.trace',c.pos,c.pos',defect a⟩

end MIPStar.Connes.Layered
