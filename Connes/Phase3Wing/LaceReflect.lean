import Connes.Phase3Wing.Reflect

/-! The difference of two projections is contractive. Reflect an
observed equality as a single difference and charge the error on its
common selector only once. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Foil Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k : ℕ} {T W : Rect d k} {A B C S : M k} {P : M d}
  {U₀ : U d} {δ α β γ ε : ℝ}
set_option maxHeartbeats 1700000

theorem difference (b : IsStarProjection B) (c : IsStarProjection C)
    (m : Square.Close α T W) :
    Square.Close α (T*B-T*C) (W*B-W*C) := by
  have u := Cross.reverse (m.R (sign b)) (m.R (sign c))
  rw [sign_R,sign_R,sign_R,sign_R] at u
  apply doubled _ (show α+α ≤ 2*α by linarith only)
  convert u using 1 <;> abel

theorem across (s : IsStarProjection S) (a : IsStarProjection A)
    (b : IsStarProjection B) (c : IsStarProjection C) (p : IsStarProjection P)
    (m : Square.Close (3*δ) (P*T) (T*A))
    (u : Step ε T T U₀ (sign s))
    (f : Square.Close α (T*weight (S+A)) T)
    (g : Square.Close β (T*weight (S+B)) T)
    (comm : Square.Close γ (T*C*S) (T*S*C))
    (h : Square.Close (10*δ) (T*A*B) (T*A*C)) :
    Square.Close (α+β+2*γ+ε+22*δ) (T*(1-A)*B) (T*(1-A)*(1-C)) := by
  have q := (anti_R s a f).trans ((Square.Close.rproj u a.one_sub).symm)
  have x := prepend p b b.one_sub m (anti_R s b g)
  have y := prepend p c c m (still_R s comm)
  have z := (x.symm.trans (h.R (sign s))).trans y
  have r := (difference b.one_sub c q).symm
  have w := r.trans (Wire.at_zero (show size _ ≤ _ from z))

  simp only [← inner_mat] at w
  rw [← sub_L] at w
  have t := w.L U₀⁻¹
  rw [← Square.L_mul,inv_mul_cancel,L_one,show L U₀⁻¹ (0 : Rect d k) = 0 from Matrix.mul_zero _] at t
  have z := Wire.of_zero t
  rw [Matrix.mul_assoc,Matrix.mul_assoc] at z
  rw [Square.Close,← size_neg]
  rw [show -(T*(1-A)*B - T*(1-A)*(1-C)) = T*((1-A)*(1-B)) - T*((1-A)*C) by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
    abel]
  exact z.trans (by linarith only)

#print axioms across
end
end MIPStar.Connes.Phase3Wing.Lace
