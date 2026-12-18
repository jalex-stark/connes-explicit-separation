module

public import Connes.MuxMeasure
public import Connes.SquarePhase
public import Connes.SquareSide
public import Connes.MuxFourier
public import Connes.MuxTrace
public import Connes.SquarePrecision

@[expose] public section
/-! MUX §6. From a uniform family of amplitude tests to an ordinary
four-answer trial on a single normalized rectangular state. -/
namespace MIPStar.Connes.Mux

open Square Win ThomGame.Analysis Matrix
noncomputable section

def unit (S : Rect d k) := ((size S : ℂ)⁻¹) • S

theorem unit_size {S : Rect d k} (e : 1/128 ≤ size S) :
    size (unit S) = 1 := by
  have h : 0 < size S := by linarith
  rw [unit,size,rectHSNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h]
  exact inv_mul_cancel₀ h.ne'

end
end MIPStar.Connes.Mux
