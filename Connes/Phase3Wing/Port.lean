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

def tolerance (t : ℕ) (δ : ℝ) := 516*δ+4*price δ (budget t)

theorem release (v : valid s f = true) (e : Layer s f n T X Q δ)
    (o : Opposed f T X δ) (c : StepTest s f n t) {y : Fin w} {i j : Fin l} {p q : K}
    (a : f y = Lens.pair i j p q (n+1)) :
    Square.Close (tolerance t δ) (weight (active (X i)+active (X j))*T) T := by
  have b (u : Fin l) : (f (s u).key.1).stage ≤ n :=
    (valid.base v u).le.trans (Nat.zero_le _)
  obtain ⟨g,h⟩ := Layer.obtain_model v e _ (b i)
  have m := c g h ⟨standin_raw v e _,o⟩ _ _ _ _ _ a
  have z := right_anti (s i).key (s j).key m
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  refine (x.trans z).mono ?_
  unfold tolerance
  linarith

theorem enough (t : ℕ) (h : 0 ≤ δ) :
    720*δ+tolerance t δ/10 ≤ 2^(t+17)*δ := by
  have z := price_width δ t
  rw [width,show 27+t=t+17+10 by omega,pow_add _ _ 10,
    mul_right_comm (2^(t+17) : ℝ)] at z
  have le : (2:ℝ)^17*δ ≤ 2^(t+17)*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) h
  unfold tolerance
  linarith only [z,le,h]

#print axioms release
#print axioms enough
end
end MIPStar.Connes.Phase3Wing
