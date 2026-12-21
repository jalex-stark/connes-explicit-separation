import Connes.BlockWing.Sound

/-! Reprice the mirror of an activated comparison in a rectangular
game. The signed anticommutator is twice the error in the polynomial
identity. Keep this factor when transferring it to the two ports. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Prism BlockWing
noncomputable section
variable {d k l w n t : ℕ} {δ a : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 1800000

theorem half_anti {P R : M d} (p : IsStarProjection P) (r : IsStarProjection R)
    (h : Slide T a (Cross.sign p) (Cross.sign r) true) :
    Square.Close (a/2) (weight (P+R)*T) T := by
  rw [Slide,AtVec,twist,if_pos rfl,L_neg,L_mul,L_mul,sign_L,sign_L,sign_L,sign_L,
    Square.Close] at h
  have y : size (weight (P+R)*T-T + (weight (P+R)*T-T)) ≤ a := by
    rw [← size_neg]
    convert h using 2
    simp only [weight_split p r,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  rw [Clip.twice] at y
  unfold Square.Close
  linarith only [y]

theorem right_anti {g : Registers T Q δ} (p q : Clip.Pin w)
    (h : Slide T a (g.u (p.1,0)) (g.u (q.1,0)) true) :
    Square.Close (480*δ+a/2) (T*weight (Clip.read Q p+Clip.read Q q)) T := by
  have t := weight_transfer (g.left_proj p) (g.left_proj q) (Clip.proj Q p)
    (Clip.proj Q q) (g.agree p) (g.agree q)
  have v := half_anti (g.left_proj p) (g.left_proj q) (anti_flip p.2 q.2 h)
  exact (t.symm.trans v).mono (by linarith)

end
end MIPStar.Connes.Phase3Wing
