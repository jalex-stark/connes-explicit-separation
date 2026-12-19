import Connes.Phase3Wing.RightArc

/-! Transport a conditional comparison across a reflected control.
The secondary tests stay on the right, and the original trit key is
used as the mirror of the selector. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k : ℕ} {T : Rect d k} {A B C S D : M k} {P : M d}
  {V : U k} {U₀ : U d} {δ α β γ ε : ℝ}
set_option maxHeartbeats 1500000

theorem anti_R (s : IsStarProjection S) (a : IsStarProjection A)
    (h : Square.Close α (T*weight (S+A)) T) :
    Square.Close α (R (sign s) (T*A)) (R (sign s) T * (1-A)) := by
  rw [Square.Close,sign_R,sign_R]
  rw [Square.Close,weight_split s a] at h
  rw [← size_neg]
  convert h using 2
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_one,
    Matrix.mul_assoc]
  abel

theorem still_R (s : IsStarProjection S) (h : Square.Close γ (T*C*S) (T*S*C)) :
    Square.Close (2*γ) (R (sign s) (T*C)) (R (sign s) T*C) := by
  rw [sign_R,sign_R,Matrix.sub_mul,Matrix.add_mul]
  exact (Cross.reverse (factor h) (Square.Close.refl (T*C))).mono (by linarith only)

theorem prepend (p : IsStarProjection P) (b : IsStarProjection B) (x : IsStarProjection D)
    (m : Square.Close (3*δ) (P*T) (T*A))
    (h : Square.Close β (R V (T*B)) (R V T*D)) :
    Square.Close (6*δ+β) (R V (T*A*B)) (R V (T*A)*D) := by
  have z := h.lproj p
  rw [R,R,← Matrix.mul_assoc P,← Matrix.mul_assoc P,
    ← Matrix.mul_assoc P,← Matrix.mul_assoc P] at z
  exact ((((m.rproj b).R V).symm.trans z).trans ((m.R V).rproj x)).mono (by linarith only)

theorem across (s : IsStarProjection S) (a : IsStarProjection A)
    (b : IsStarProjection B) (c : IsStarProjection C) (p : IsStarProjection P)
    (m : Square.Close (3*δ) (P*T) (T*A))
    (u : Step ε T T U₀ (sign s))
    (f : Square.Close α (T*weight (S+A)) T)
    (g : Square.Close β (T*weight (S+B)) T)
    (k : Square.Close γ (T*C*S) (T*S*C))
    (h : Square.Close (10*δ) (T*A*B) (T*A*C)) :
    Square.Close (2*α+β+2*γ+2*ε+22*δ) (T*(1-A)*B) (T*(1-A)*(1-C)) := by
  have q := anti_R s a f
  have x := (prepend p b b.one_sub m (anti_R s b g)).trans (q.rproj b.one_sub)
  have y := (prepend p c c m (still_R s k)).trans (q.rproj c)
  have z := (x.symm.trans (h.R (sign s))).trans y
  have v := (Square.Close.rproj u a.one_sub)
  have t := ((v.rproj b.one_sub).trans z).trans (v.rproj c).symm
  rw [L,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc] at t
  have w := t.L U₀⁻¹
  change Square.Close _ (L U₀⁻¹ (L U₀ _)) (L U₀⁻¹ (L U₀ _)) at w
  rw [← Square.L_mul,← Square.L_mul,inv_mul_cancel,L_one,L_one] at w
  rw [Square.Close,← size_neg]
  rw [show -(T*(1-A)*B - T*(1-A)*(1-C)) = T*((1-A)*(1-B)) - T*((1-A)*C) by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
    abel]
  exact w.mono (by linarith only)

#print axioms across
end
end MIPStar.Connes.Phase3Wing.Foil
