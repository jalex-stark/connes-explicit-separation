import Connes.Phase3Gap.BayBoard

/-! Two masked comparisons determine one approximate reflection. The
right masks need only be complementary on the state. No commutation
between the two right measurements is required. -/
namespace MIPStar.Connes.Phase3Gap.Fork
open Square Matrix AltPort
noncomputable section
set_option maxHeartbeats 1800000

theorem combined {d k : ℕ} {P : M d} {B C R S : M k} {a b c : ℝ} {T : Rect d k}
    (p : IsStarProjection P) (r : IsStarProjection R) (s : IsStarProjection S)
    (e : Square.Close a (T*B+T*C) T)
    (f : Square.Close b (P*T*B) (T*R))
    (g : Square.Close c (P*T*C) (T*S)) :
    Step (2*(a+b+c)) T T (Clip.reflect p) (Clip.reflect r * Clip.reflect s) := by
  let U := (Clip.reflect p).val
  let V := (Clip.reflect r).val
  let W := (Clip.reflect s).val
  have ww : W*W = 1 := by
    change (1-(S+S))*(1-(S+S)) = 1
    rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,s.isIdempotentElem.eq]
    abel
  have up : U*P = -P := by
    change (1-(P+P))*P = -P
    rw [sub_mul,add_mul,one_mul,p.isIdempotentElem.eq]
    abel
  let D := (P*(T*B+T*C)+T*R+U*(P*T*C)) - (P*T+P*T*B+U*(T*S))
  have h : size D ≤ a+b+c := ((e.lproj p).add f.symm).add (g.left (Clip.reflect p))
  have eq : U*T*W-T*V = D+D := by
    unfold D
    rw [← Matrix.mul_assoc U (P*T),← Matrix.mul_assoc U P,up,Matrix.neg_mul,Matrix.neg_mul]
    simp only [V,W,Clip.reflect,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_add,Matrix.mul_assoc]
    unfold U
    simp only [Clip.reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul]
    abel
  have l : Square.Close (2*(a+b+c)) (U*T*W) (T*V) := by
    rw [Square.Close,eq,Clip.twice]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have q : Square.Close _ (U*T*W*W) (T*V*W) := l.right (Clip.reflect s)
  rw [Matrix.mul_assoc _ W W,ww,Matrix.mul_one,Matrix.mul_assoc T] at q
  exact q

#print axioms combined
end
end MIPStar.Connes.Phase3Gap.Fork
