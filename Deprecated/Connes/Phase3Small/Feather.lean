import Deprecated.Connes.Phase3Small.SpurRead
import Connes.ClipTurn

/-! A moved row can report three outcomes. It always reports one bit and
reports the other only on the positive branch. One corner of the
commutator is controlled there. The other follows by adjunction using
the full mirror already available at the old column. -/
namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Weft AltPort
noncomputable section

variable {d k : ℕ} {T : Rect d k} {a b c : ℝ}
    {P Q : M d} {A B C : M k}

theorem corner (p : IsStarProjection P) (q : IsStarProjection Q)
    (v : IsStarProjection C)
    (f : Square.Close a (P*T) (T*A))
    (g : Square.Close c (Q*(T*A)) (T*A*C)) :
    size ((1-P)*Q*P*T) ≤ 2*a+c := by
  have t := ((f.lproj q).trans g).trans (f.symm.rproj v)
  have l := t.lproj p.one_sub
  have e : (1-P)*(P*T*C) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
      p.isIdempotentElem.eq,sub_self,Matrix.zero_mul,Matrix.zero_mul]
  rw [Square.Close,e,sub_zero] at l
  simp only [Matrix.mul_assoc] at l ⊢
  linarith only [l]

theorem reverse (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (w : IsStarProjection B)
    (f : Square.Close a (P*T) (T*A)) (h : Square.Close b (Q*T) (T*B))
    (g : size ((1-P)*Q*P*T) ≤ c) :
    size (P*Q*(1-P)*T) ≤ c+4*a+2*b := by
  have z : size (Tᴴ*P*Q*(1-P)) ≤ c := by
    rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_mul,conjTranspose_conjTranspose,p.one_sub.isSelfAdjoint.isHermitian.eq,
      q.isSelfAdjoint.isHermitian.eq,p.isSelfAdjoint.isHermitian.eq]
    simpa only [size,Matrix.mul_assoc] using g
  have t := Clip.turn u w p q (Clip.adjoint f p u) (Clip.adjoint h q w) z
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_mul,p.one_sub.isSelfAdjoint.isHermitian.eq,
      q.isSelfAdjoint.isHermitian.eq,p.isSelfAdjoint.isHermitian.eq]
  simpa only [size,Matrix.mul_assoc] using t

theorem turn (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (w : IsStarProjection B) (v : IsStarProjection C)
    (f : Square.Close a (P*T) (T*A)) (h : Square.Close b (Q*T) (T*B))
    (g : Square.Close c (Q*(T*A)) (T*A*C)) :
    size (Q*P*T-P*Q*T) ≤ 8*a+2*b+2*c := by
  have z := corner p q v f g
  have t := reverse p q u w f h z
  have e : Q*P*T-P*Q*T = (1-P)*Q*P*T - P*Q*(1-P)*T := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [e]
  apply le_trans (Square.size_sub_le _ _)
  linarith only [z,t]

#print axioms corner
#print axioms reverse
#print axioms turn
end
end MIPStar.Connes.Phase3Small.Feather
