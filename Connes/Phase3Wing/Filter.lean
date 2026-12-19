import Connes.Phase3Wing.RightArc

/-! A conditional test and the cost of its two mirrors may all have
different prices. Keep the observed errors when bounding the reversed
corner, and when transporting a test along a product. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P Q : M d} {A B : M k}
  {X : Obs d} {a b δ : ℝ}
set_option maxHeartbeats 1500000

theorem near (h : Meet T X A B δ) (u : IsStarProjection A)
    (v : IsStarProjection B) (q : IsStarProjection Q)
    (g : Square.Close b (Q*T) (T*B)) :
    Square.Close (28*δ+2*b) (T*A*B) (T*B*A) := by
  have i := small_corner h u v
  have j := turn (active_proj X) q u v h.key g i
  rw [Square.Close,show T*A*B-T*B*A = T*A*B*(1-A)-T*(1-A)*B*A by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.sub_mul]
    abel]
  exact (size_sub_le _ _).trans ((add_le_add i j).trans (by linarith only))

theorem commute (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (t : Meet T X A B δ) :
    AtVec T (8*a+16*b+112*δ) (sign p * sign q) (sign q * sign p) := by
  have k := ((active_product p v g h).trans (Foil.near t u v q g)).trans
    (active_product q u h g).symm
  have z := factor (factor k)
  rw [AtVec,Square.L_mul,Square.L_mul,sign_L,sign_L,sign_L,sign_L,Square.Close,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add]
  apply le_trans _ (show 2*(2*(b+a+(28*δ+2*b)+(a+b))) ≤ 8*a+16*b+112*δ by linarith only)
  rw [Square.Close] at z
  convert z using 2
  abel

theorem restrictive (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (t : Meet T X A B δ) :
    Square.Close (4*a+12*b+132*δ) (L (sign q) (T+L (sign p) T))
      ((face X 0*T+face X 0*T)+(face X 0*T+face X 0*T)-(P*T+P*T)) := by
  have m := Foil.near t u v q g
  have z := ((active_product q u h g).trans m.symm).trans (meet_slot t v).symm
  have w := Cross.reverse (factor (factor z)) (Square.Close.refl (P*T+P*T))
  rw [combine,sign_L,Matrix.mul_add]
  exact w.mono (by linarith only)

#print axioms commute
#print axioms restrictive
end
end MIPStar.Connes.Phase3Wing.Foil
