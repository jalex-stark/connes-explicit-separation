import Connes.Phase3Wing.VeinCenter

/-! Keep the two mirror prices distinct. Compare the signed products
using the right-hand actions before expanding commutators. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Cross
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P Q : M d} {A B : M k}
  {X : Obs d} {a b δ : ℝ}
set_option maxHeartbeats 1900000

theorem interchange (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (t : Meet T X A B δ) :
    AtVec T (4*a+8*b+112*δ) (sign p * sign q) (sign q * sign p) := by
  have m := dual p u h
  have n := dual q v g
  have c := factor (factor (Graft.near t u v q g))
  have w : Square.Close (2*(2*(28*δ+b))) (R (sign u*sign v) T) (R (sign v*sign u) T) := by
    rw [R_mul,R_mul,sign_R,sign_R,sign_R,sign_R,Square.Close]
    rw [Square.Close] at c
    convert c using 2
    simp only [Matrix.sub_mul,Matrix.add_mul]
    abel
  have r := ((Square.Close.trans (m.comp n) w).trans (Square.Close.symm (n.comp m)))
  exact r.mono (by linarith only)

theorem restricted (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (h : Square.Close a (P*T) (T*A)) (g : Square.Close b (Q*T) (T*B))
    (t : Meet T X A B δ) :
    Square.Close (4*a+8*b+132*δ) (L (sign q) (T+L (sign p) T))
      ((face X 0*T+face X 0*T)+(face X 0*T+face X 0*T)-(P*T+P*T)) := by
  have m := Graft.near t u v q g
  have z := ((active_product q u h g).trans m.symm).trans (meet_slot t v).symm
  have w := Cross.reverse (factor (factor z)) (Square.Close.refl (P*T+P*T))
  rw [Cross.combine,sign_L,Matrix.mul_add]
  exact w.mono (by linarith only)

#print axioms interchange
#print axioms restricted
end
end MIPStar.Connes.Phase3Wing.Vein
