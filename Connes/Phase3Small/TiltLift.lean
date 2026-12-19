import Connes.Phase3Small.TiltHalf

/-! A conditional comparison on one half extends to the whole state
if the first sign exchanges the two halves. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix AltPort
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ}

theorem lift {A B P S : M d} {H : M k} {u : U d} {v : U k}
    (ha : IsStarProjection A) (hb : IsStarProjection B) (hh : IsStarProjection H)
    (ea : A*P = A) (eb : B*S = B)
    (hu : u.val = 1 - (2:ℂ) • P)
    (m : Square.Close (2*δ) (P*T) (S*T))
    (f : Square.Close (29*δ) (u.val*(T*H)) ((T-T*H)*v.val))
    (t : Square.Close (8*δ) (A*(T*H)) (B*(T*H))) :
    Square.Close (78*δ) (A*T) (B*T) := by
  let X := T*H
  let Y := T-T*H
  have l := f.lproj ha
  have r := f.lproj hb
  have p := (m.rproj hh).lproj hb
  rw [← Matrix.mul_assoc,hu,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,ea,
      Matrix.sub_mul,Matrix.smul_mul,two_smul,show ∀ z : Rect d k, z-(z+z) = -z by intro z; abel] at l
  rw [← Matrix.mul_assoc,hu,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
      Matrix.sub_mul,Matrix.smul_mul,two_smul,Matrix.mul_assoc _ P] at r
  rw [Matrix.mul_assoc P,Matrix.mul_assoc S,← Matrix.mul_assoc B S,eb] at p
  have z := (Square.Close.refl (B*X)).add (p.add p).neg
  rw [← sub_eq_add_neg,← sub_eq_add_neg,
    show B*X - (B*(T*H)+B*(T*H)) = -(B*X) by dsimp [X]; abel] at z
  have q := ((l.symm.trans t.neg).trans z.symm).trans r
  rw [← Matrix.mul_assoc A,← Matrix.mul_assoc B,Square.Close,← Matrix.sub_mul,
    size,rectHSNorm_mul_unitary] at q
  have j : Square.Close (70*δ) (A*Y) (B*Y) := by
    unfold Square.Close size Y
    linarith only [q]
  have a := t.add j
  rw [← Matrix.mul_add,← Matrix.mul_add,show T*H+Y=T by unfold Y; abel] at a
  exact a.mono (by linarith)

#print axioms lift
end
end MIPStar.Connes.Phase3Small.Tilt
