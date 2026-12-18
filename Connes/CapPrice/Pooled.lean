module

public import Connes.QuickMatch.Pooled
public import Connes.CapPrice.Sample

@[expose] public section
/-!
# Pooled test at shorter times

Adapt OneMatch.PriceBound and Pool. The corrected tuple costs 512
on the input energy root, so the same absorption works at n ≥ 2³². The sharper samples support a 4/5 polarization.
-/
namespace MIPStar.Connes.CapPrice

open Matrix ThomGame.Analysis Crown Terminal Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

open QuickMatch (Control)
open Lines (heat_real form_bounds form_pos)
open OneMatch ( energy_sum clip_left clip_right clip_op)
variable [NeZero m] [NeZero h] {D : CMatrix m} {s : ℝ}

theorem dual {e : ℝ} (hd : V - heat W n V = D) (hs : (metric m).dot V D = s)
    (hy : Real.sqrt (matrixCoordinateEnergy W Y) ≤ e) :
    (metric m).dot D Y ≤ 2/5*s + 5/8*n*e^2 := by
  have he := (form_bounds W n Y).2.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hy).2 (Nat.cast_nonneg _))
  have hp : (metric m).dot V (Y - heat W n Y) = (metric m).dot D Y := by
    rw [← hd,Form.sub',Form.sub,heat_adj]
  have hz := form_pos W n (Y - (4/5:ℝ) • V)
  rw [map_sub,heat_real,sub_sub_sub_comm,← smul_sub,hd,Form.sub,Form.scale,
    (metric m).sub' V,(metric m).sub' Y,Form.scale',Form.scale',hs,hp,(metric m).flip Y D] at hz
  linarith only [hz,he]

def limit (w : Window) := 8/5*(w.steps:ℝ)*w.root^2 + 48*w.buffer^2

omit [NeZero h] in
theorem move_bound (hn : (2:ℝ)^32 ≤ n) (hd : hsNorm D^2 ≤ s/2)
    (he : (n:ℝ)*matrixCoordinateEnergy W X ≤ 4*s)
    (hy : hsNorm (X-Y) ≤ 512*Real.sqrt (matrixCoordinateEnergy W X) + b) :
    (metric m).dot D (X-Y) ≤ 1/32*s + 16*b^2 := by
  refine ((dot_cs _ _).trans (mul_le_mul_of_nonneg_left hy (hsNorm_nonneg _))).trans ?_
  have hh := (mul_le_mul_of_nonneg_right hn (matrixCoordinateEnergy_nonneg W X)).trans he
  have hl := sq_nonneg (hsNorm D - 2^15 * Real.sqrt (matrixCoordinateEnergy W X))
  rw [sub_sq,mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg W X)] at hl
  linarith only [hd,hh,hl,sq_nonneg (hsNorm D-32*b),sq_nonneg (hsNorm D)]

variable {I : Type*} [Fintype I]

end
end MIPStar.Connes.CapPrice
