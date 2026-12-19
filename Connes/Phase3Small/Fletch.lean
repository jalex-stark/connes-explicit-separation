import Connes.Phase3Small.Feather

/-! A conditional row can also remain on the left. Its two old columns
carry the two bits. A full left representative of each bit gives the
commutator estimate needed for the balanced reconstruction. -/
namespace MIPStar.Connes.Phase3Small.Fletch
open Square Matrix AltPort
noncomputable section

variable {d k : ℕ} {T : Rect d k} {e f g h : ℝ}
    {P Q R S : M d} {A B : M k}

theorem flip (s : IsStarProjection S) (r : IsStarProjection R) (b : IsStarProjection B)
    (w : Square.Close h (S*(R*T)) (R*T*B)) :
    Square.Close h (B*(Tᴴ*R)) (Tᴴ*R*S) := by
  rw [Square.Close,size,← rectHSNorm_conjTranspose,conjTranspose_sub,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,r.isSelfAdjoint.isHermitian.eq,
    s.isSelfAdjoint.isHermitian.eq,b.isSelfAdjoint.isHermitian.eq]
  exact w.symm

theorem right (q : IsStarProjection Q) (r : IsStarProjection R)
    (s : IsStarProjection S) (a : IsStarProjection A) (b : IsStarProjection B)
    (v : Square.Close f (R*T) (T*A)) (y : Square.Close g (Q*T) (T*B))
    (w : Square.Close h (S*(R*T)) (R*T*B)) :
    size (T*A*B-T*B*A) ≤ 8*f+2*g+2*h := by
  have t := Feather.turn a b r q s (Clip.adjoint v r a) (Clip.adjoint y q b) (flip s r b w)
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_mul,a.isSelfAdjoint.isHermitian.eq,b.isSelfAdjoint.isHermitian.eq]
  simpa only [size,Matrix.mul_assoc] using t

theorem left (p : IsStarProjection P) (q : IsStarProjection Q) (r : IsStarProjection R)
    (s : IsStarProjection S) (a : IsStarProjection A) (b : IsStarProjection B)
    (x : Square.Close e (P*T) (T*A)) (y : Square.Close g (Q*T) (T*B))
    (v : Square.Close f (R*T) (T*A)) (w : Square.Close h (S*(R*T)) (R*T*B)) :
    size (Q*P*T-P*Q*T) ≤ 2*e+4*g+8*f+2*h := by
  have z₁ := (x.lproj q)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at z₁
  have z₂ := (y.lproj p)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at z₂
  have z₃ : Square.Close (8*f+2*g+2*h) (T*A*B) (T*B*A) := right q r s a b v y w
  exact (((z₁.trans (y.rproj a)).trans z₃.symm).trans (z₂.trans (x.rproj b)).symm).mono
    (by linarith)

#print axioms flip
#print axioms right
#print axioms left
end
end MIPStar.Connes.Phase3Small.Fletch
