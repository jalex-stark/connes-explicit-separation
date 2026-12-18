module

public import Connes.CrownRelative

@[expose] public section
/-! Cauchy–Schwarz for the positive, possibly degenerate Dirichlet
form in CrownDirichlet. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown

theorem form_cs {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Form E) (x y : E) :
    f.dot x y ≤ Real.sqrt (f.dot x x) * Real.sqrt (f.dot y y) := by
  have h (a b : ℝ) :
      0 ≤ a^2 * f.dot x x - 2*a*b*f.dot x y + b^2 * f.dot y y := by
    have t := f.pos (a • x - b • y)
    rw [f.sub, f.sub', f.sub', f.scale, f.scale, f.scale, f.scale, f.scale',
      f.scale', f.scale', f.scale', f.flip y x] at t
    linarith only [t]
  rcases le_or_gt (f.dot x y) 0 with he | he
  · exact he.trans (by positivity)
  apply (sq_le_sq₀ he.le (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (f.pos _),Real.sq_sqrt (f.pos _)]
  rcases (f.pos x).eq_or_lt with hz | hp
  · have v := h (f.dot y y + 1) (f.dot x y)
    rw [← hz] at v
    linarith only [v,mul_nonneg (f.pos y) (sq_nonneg (f.dot x y)),pow_pos he 2]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h (f.dot x y) (f.dot x x)]

variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)

theorem step_cs (X Z : CMatrix d) :
    (metric d).dot (X - matrixLazyMarkov U X) Z ≤
      Real.sqrt (cost U X) * Real.sqrt (cost U Z) := by
  have t := form_cs (movement U) X Z
  rw [movement_self,movement_self] at t
  exact t

theorem cost_triangle (X Y : CMatrix d) :
    Real.sqrt (cost U (X+Y)) ≤ Real.sqrt (cost U X) + Real.sqrt (cost U Y) := by
  have h := form_cs (movement U) X Y
  rw [movement_self,movement_self] at h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq, Real.sq_sqrt (cost_pos _ _),Real.sq_sqrt (cost_pos _ _),
    ← movement_self, (movement U).add, (movement U).add', (movement U).add',
    (movement U).flip Y X, movement_self,movement_self]
  linarith only [h]

theorem cost_move (X Y : CMatrix d) :
    Real.sqrt (cost U Y) ≤ Real.sqrt (cost U X) + hsNorm (X-Y) := by
  have t := cost_triangle U X (Y-X)
  rw [show X+(Y-X)=Y by abel] at t
  apply t.trans
  rw [hsNorm_sub_comm X Y,cost_egy U (Y-X)]
  exact add_le_add_right (matrixCoordinateEnergy_sqrt_le_hsNorm U (Y-X)) _

#print axioms cost_move
#print axioms step_cs
end MIPStar.Connes.Accel
