module

public import Connes.ThermalPotential

@[expose] public section
/-! HEAT §1. Treat the whole heat power as one positive quadratic form.
Its square root controls distance and obeys the triangle inequality. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Thermal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (n : ℕ)

theorem under (X : CMatrix d) :
    hsNorm (X-heat U n X)^2 ≤ (metric d).dot (X-heat U n X) X := by
  have k := firm_power U n X
  rw [← metric_self (X - heat U n X), Form.sub, Form.sub', Form.sub',
    (metric d).flip (heat U n X) X,metric_self,metric_self,Form.sub,
    (metric d).flip (heat U n X) X,metric_self]
  linarith only [k]

def step : Form (CMatrix d) where
  dot X Y := (metric d).dot (X - heat U n X) Y
  flip X Y := by
    rw [Form.sub,Form.sub,heat_adj,(metric d).flip Y X,(metric d).flip (heat U n Y) X]
  add X Y Z := by rw [map_add,add_sub_add_comm,Form.add]
  scale a X Y := by
    rw [← Complex.coe_smul,map_smul,← smul_sub,Complex.coe_smul,Form.scale]
  pos X := (sq_nonneg _).trans (under U n X)

def length (X : CMatrix d) := Real.sqrt ((step U n).dot X X)

theorem length_pos (X : CMatrix d) : 0 ≤ length U n X := Real.sqrt_nonneg _

theorem length_sq (X : CMatrix d) :
    length U n X ^ 2 = (metric d).dot (X-heat U n X) X :=
  Real.sq_sqrt ((step U n).pos X)

theorem dist (X : CMatrix d) : hsNorm (X-heat U n X) ≤ length U n X := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (length_pos _ _ _)).mp
  rw [length_sq]
  exact under U n X

theorem bound (X : CMatrix d) : length U n X ≤ hsNorm X := by
  apply (sq_le_sq₀ (length_pos _ _ _) (hsNorm_nonneg _)).mp
  rw [length_sq,Form.sub,metric_self,(metric d).flip (heat U n X) X]
  linarith only [firm_power U n X,sq_nonneg (hsNorm (heat U n X))]

theorem cs (X Y : CMatrix d) :
    (metric d).dot (X-heat U n X) Y ≤ length U n X * length U n Y :=
  Accel.form_cs (step U n) X Y

theorem diff (X Y : CMatrix d) :
    length U n (X-Y) ≤ length U n X + length U n Y := by
  apply (sq_le_sq₀ (length_pos _ _ _) (add_nonneg (length_pos _ _ _) (length_pos _ _ _))).mp
  let Q := step U n
  have c := Accel.form_cs Q X (-Y)
  have h (A B : CMatrix d) : Q.dot A (-B) = -Q.dot A B := by
    rw [← neg_one_smul ℝ B,Q.scale']; ring
  rw [h,h,Q.flip (-Y) Y,h,neg_neg] at c
  unfold length
  rw [Real.sq_sqrt (Q.pos _),add_sq,Real.sq_sqrt (Q.pos _),Real.sq_sqrt (Q.pos _),
    Q.sub,Q.sub',Q.sub',Q.flip Y X]
  linarith only [c]

theorem move (X Z : CMatrix d) :
    length U n X ≤ length U n Z + hsNorm (Z-X) := by
  have h := diff U n Z (Z-X)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add le_rfl (bound U n _))

#print axioms cs
#print axioms move
end
end MIPStar.Connes.Heat
