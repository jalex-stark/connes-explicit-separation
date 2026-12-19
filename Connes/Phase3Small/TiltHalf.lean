import Connes.Phase3Small.SpurBound

/-! Recover a comparison on the hidden side by anticommuting signs.
All estimates in this file refer to the unconditioned state T. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix AltPort
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {X Y : Rect d k}

theorem halve (h : Square.Close δ (X+X) (Y+Y)) :
    Square.Close (δ/2) X Y := by
  rw [Square.Close,add_sub_add_comm,← two_smul ℂ _,size,rectHSNorm_smul,
    Complex.norm_ofNat] at h
  rw [Square.Close,size]
  linarith

theorem fork (g : Snap T (6*δ)) {i j m : J} (hi : i ≠ 0) (hj : j ≠ m)
    {B : M k} (near : Square.Close δ
      ((g.p 0).pick (fun a => decide (Win.sign a m = true))*T) (T*B)) :
    Square.Close (29*δ) ((g.u i j).val * (T*B)) ((T - T*B)*(g.v i j).val) := by
  let P := (g.p 0).pick (fun a => decide (Win.sign a m = true))
  have meet := g.crossed hi hj
  have mate := g.mate i j
  change Square.Close _ ((g.u i j).val * ((g.u 0 m).val*T))
    (pm true • ((g.u 0 m).val*(T * (g.v i j).val))) at meet
  have f : (g.u 0 m).val = 1 - (2:ℂ) • P := Snap.signed _ _
  rw [f,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul] at meet
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,← Matrix.mul_assoc P,
    Matrix.mul_sub,Matrix.mul_smul,show pm true = -1 from rfl,neg_one_smul,two_smul,two_smul] at meet
  change Square.Close _ ((g.u i j).val*T) (T*(g.v i j).val) at mate
  have b := mate.add meet.neg
  rw [neg_neg,← sub_eq_add_neg,sub_sub_cancel] at b
  rw [show T*(g.v i j).val + (T*(g.v i j).val - (P*T*(g.v i j).val+P*T*(g.v i j).val)) =
      (T-P*T)*(g.v i j).val + (T-P*T)*(g.v i j).val by rw [Matrix.sub_mul]; abel] at b
  have d' := halve b
  have l := near.symm.L (g.u i j)
  have r := ((Square.Close.refl T).add near.neg).R (g.v i j)
  rw [← sub_eq_add_neg,← sub_eq_add_neg] at r
  exact ((l.trans d').trans r).mono (by linarith)

#print axioms fork
end
end MIPStar.Connes.Phase3Small.Tilt
