import Connes.Phase3Obstruction.SolarShape

/-! Apply SolarCompare to the three positive shifts as in AggregateTurn.
The first step of the average leaves one exceptional displacement on
each of the last three axes. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open AltPort Crown ConnesSeven Weighted Heat Hinge Finset Accel
variable {d : ℕ} {B : Base d} {X : CMatrix d} {a b c m e q : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
noncomputable section

def blend (B : Base d) (X : CMatrix d) := Comet.joint (initial B) X

theorem shift (B : Base d) (X : CMatrix d) (x : UnitaryMatrix d) :
    4*disp x (blend B X) ≤ disp x (act B.r⁻¹ X) + disp x (act B.t⁻¹ X) +
      (disp x (act B.u⁻¹ X) + disp x (act B.v⁻¹ X)) := by
  rw [disp_ad,disp_ad,disp_ad,disp_ad]
  exact Comet.translate (initial B) X x

theorem rows (w : Five B X a b c m e) (h : Passed X q (propagation B)) (hx : IsSelfAdjoint X) :
    Five B (blend B X) ((4*a+16*q)/4) ((4*b+16*q)/4) ((4*a+4*b+6*c+m+4*e+22*q)/4)
      ((4*a+4*b+6*m+e+4*c+12*q)/4) ((4*a+4*b+6*e+c+4*m+32*q)/4) := by
  have i0 : Compared B X q := by
    have l : act (1 : UnitaryMatrix d) X = X := by
      change (1 : CMatrix d)*X*star (1 : CMatrix d) = X
      simp
    have u : Compared B (act 1 X) q := from_suffix h hx 0
    rwa [l] at u
  have i1 : Compared B (act B.r⁻¹ X) q := from_suffix h hx 1
  have i2 : Compared B (act B.r X) q := from_suffix h hx 2
  have i3 : Compared B (act B.t⁻¹ (act B.r⁻¹ X)) q := by
    rw [← act_mul]; exact from_suffix h hx 3
  have i4 : Compared B (act B.t⁻¹ (act B.r X)) q := by
    rw [← act_mul]; exact from_suffix h hx 4
  have r := w.rotate i0
  have t := w.tilt i0
  have u := w.right i0 i1 i3
  have v := w.left i0 i2 i4
  constructor
  · linarith only [shift B X B.a,r.one,t.one,u.one,v.one]
  · linarith only [shift B X B.b,r.two,t.two,u.two,v.two]
  · linarith only [shift B X B.c,r.three,t.three,u.three,v.three]
  · linarith only [shift B X B.d1,r.four,t.four,u.four,v.four]
  · linarith only [shift B X B.e,r.five,t.five,u.five,v.five]

theorem axes (B : Base d) (X : CMatrix d) :
    speed B.H X ^ 2 = disp B.a X ^ 2 + disp B.b X ^ 2 + disp B.c X ^ 2 +
      disp B.d1 X ^ 2 + disp B.e X ^ 2 := by
  rw [speed_sq,totalFive]
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

theorem averaged (h : Passed X q (propagation B)) (hx : IsSelfAdjoint X) (hp : 0 ≤ q) :
    4*speed B.H (blend B X) ≤ 15*speed B.H X + 47*q := by
  have w : Five B X (disp B.a X) (disp B.b X) (disp B.c X) (disp B.d1 X) (disp B.e X) :=
    ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
  have a := rows w h hx
  apply le_of_sq_le_sq _ (by have := speed_pos B.H X; positivity)
  rw [mul_pow,axes B (blend B X)]
  linarith only [moved (axes B X) (speed_pos _ _) hp,
    pow_le_pow_left₀ (disp_pos _ _) a.one 2,pow_le_pow_left₀ (disp_pos _ _) a.two 2,
    pow_le_pow_left₀ (disp_pos _ _) a.three 2,pow_le_pow_left₀ (disp_pos _ _) a.four 2,
    pow_le_pow_left₀ (disp_pos _ _) a.five 2]

#print axioms averaged
end
end MIPStar.Connes.Phase3Obstruction.Solar
