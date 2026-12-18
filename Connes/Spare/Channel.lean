module

public import Connes.Padding.Fixed
public import Connes.Bands.Interface
public import Connes.TerminalWindow
public import Connes.Refine.Recover
public import Connes.GyzInterface
public import Connes.Direct.Parameters
public import Connes.ThermalStep

@[expose] public section
/-! The distance to an enlarged algebra and the energy of its
compression. The power displacement is charged quadratically. -/
namespace MIPStar.Connes.Spare

open Matrix ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    {r : Plan} {w : Window}

theorem triangle {N : ℕ} (s : ℕ) (X Y Z : CMatrix N) :
    rectHSNorm s (X-Z) ≤ rectHSNorm s (X-Y) + rectHSNorm s (Y-Z) := by
  simpa only [sub_add_sub_cancel] using rectHSNorm_add_le s (X-Y) (Y-Z)

/-- The heat-iterate form estimate of TerminalRecover applies to every
almost fixed contraction. This formulation allows compression. -/
theorem energy (X : CMatrix m) (hx : matrixOpNorm X ≤ 1)
    (hu : hsNorm (heat W w.total X - X) ≤ w.mixed) :
    matrixCoordinateEnergy W X ≤ 2*(w.mixed/w.total) + 2*w.mixed^2 := by
  rw [hsNorm_sub_comm] at hu
  have hn := (hsNorm_le_matrixOpNorm X).trans hx
  have ht := ((Lines.form_bounds W w.total X).1.trans (dot_cs _ _)).trans
    ((mul_le_of_le_one_left (hsNorm_nonneg _) hn).trans hu)
  have hv : (0:ℝ) < w.total := by rw [Window.total_cast]; positivity
  rw [mul_comm] at ht
  have he := (le_div_iff₀ hv).mpr ht
  have hb := matrixIntertwiningEnergy_perturb_le m W W X (heat W w.total X)
  rw [matrixIntertwiningEnergy_eq_coordinate,matrixIntertwiningEnergy_eq_coordinate,
    rectHSNorm_eq_hsNorm] at hb
  have hl := pow_le_pow_left₀ (hsNorm_nonneg _) hu 2
  linarith only [he,hb,hl]

end
end MIPStar.Connes.Spare
