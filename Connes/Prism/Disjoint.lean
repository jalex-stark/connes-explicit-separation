module

public import Connes.Prism.Orthogonal

@[expose] public section
/-! Transport conditional orthogonality through the absolute value of the state. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Clip Trit
noncomputable section
variable {d k : ℕ} {P R : M d} {A B Q : M k} {a : ℝ} {T : Rect d k}

theorem absence (q : IsStarProjection Q)
    (h : Square.Close a (P*T) (T*A)) (u : size (P*T*Q) ≤ a) :
    size (matrixRectAbs T*A*Q) ≤ 2*a := by
  rw [Matrix.mul_assoc,keep_size,← Matrix.mul_assoc]
  exact (h.symm.rproj q).bound.trans ((add_le_add u le_rfl).trans (by linarith))

theorem absence_rev (b : IsStarProjection B) (q : IsStarProjection Q)
    (g : Square.Close a (R*T) (T*B)) (v : size (R*T*Q) ≤ a) :
    size (Q*(B*matrixRectAbs T)) ≤ 2*a := by
  rw [size,← rectHSNorm_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    b.isSelfAdjoint.isHermitian.eq,q.isSelfAdjoint.isHermitian.eq,
    (matrixRectAbs_isHermitian T).eq]
  exact absence q g v

theorem passed_size (T : Rect d k) (s : IsStarProjection A) (b : IsStarProjection B) :
    size (T*B*A) = size (A*(B*matrixRectAbs T)) := by
  rw [size, size, ← rectHSNorm_conjTranspose 1 (A*(B*matrixRectAbs T)),conjTranspose_mul,
    conjTranspose_mul,b.isSelfAdjoint.isHermitian.eq,s.isSelfAdjoint.isHermitian.eq,
    (matrixRectAbs_isHermitian T).eq,← size,← size]
  rw [Matrix.mul_assoc,← keep_size,← Matrix.mul_assoc]

theorem disjoint (p : IsStarProjection P) (r : IsStarProjection R)
    (s : IsStarProjection A) (b : IsStarProjection B) (q : IsStarProjection Q)
    (n : 0 ≤ a) (h : Square.Close a (P*T) (T*A)) (g : Square.Close a (R*T) (T*B))
    (u : size (P*T*(1-Q)) ≤ a) (v : size (R*T*Q) ≤ a) :
    size (R*(P*T)) ≤ 14*a := by
  have z : size (A*(B*matrixRectAbs T)) ≤ 6*(2*a) :=
    overlap (a := 2*a) (Q := Q) s b (matrixRectAbs_isHermitian T)
      (by linarith only [n]) (through_abs p s h) (through_abs r b g)
      (absence q.one_sub h u) (absence_rev b q g v)
  have t : Square.Close (a+a) (R*(P*T)) (T*B*A) := Cross.active_product r s h g
  apply t.bound.trans
  rw [passed_size T s b]
  linarith only [z]

theorem part (p : IsStarProjection P) (s : IsStarProjection A)
    (q : IsStarProjection Q)
    (h : Square.Close (5*a) (P*T) (T*A*Q))
    (g : size (P*T*(1-A)) ≤ 3*a) :
    ∃ B : M k, IsStarProjection B ∧ Square.Close (32*a) (P*T) (T*B) := by
  let H := A*Q*A
  have herm : IsHermitian H := by
    rw [IsHermitian]
    simp only [H,conjTranspose_mul,s.isSelfAdjoint.isHermitian.eq,
      q.isSelfAdjoint.isHermitian.eq,Matrix.mul_assoc]
  have t := (Wire.skip g).symm.trans (h.rproj s)
  have e : Square.Close (3*a+5*a) (H*Tᴴ) (Tᴴ*P) := by
    rw [Square.Close,size,← rectHSNorm_conjTranspose,conjTranspose_sub,
      conjTranspose_mul H Tᴴ,conjTranspose_mul Tᴴ P,conjTranspose_conjTranspose,herm.eq,
      p.isSelfAdjoint.isHermitian.eq]
    simp only [H,Matrix.mul_assoc] at t ⊢
    exact t.symm
  have u := adjoint (round_mirror herm p e) (matrixHalfProjection_isStarProjection _) p
  rw [conjTranspose_conjTranspose] at u
  exact ⟨_,matrixHalfProjection_isStarProjection _,u.mono (by linarith)⟩

#print axioms disjoint
#print axioms part
end
end MIPStar.Connes.Prism
