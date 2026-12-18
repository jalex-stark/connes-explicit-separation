module

public import Connes.ClipMeet
public import Connes.ClipSplit

@[expose] public section
/-! CLIP §2. A single conditional comparison suffices to realize
both branches as long as both signs have mirrors. -/
namespace MIPStar.Connes.Clip

open ThomGame.Analysis Matrix Square Trit
open scoped MatrixOrder ComplexOrder
noncomputable section

variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {P Q : M d} {A B : M k}

def Copy (T : Rect d k) (A : M k) (δ : ℝ) :=
  ∃ P : M d, IsStarProjection P ∧ Square.Close (40*δ) (P*T) (T*A)

theorem Copy.other (h : Copy T A δ) : Copy T (1-A) δ := by
  obtain ⟨P,p,h⟩ := h
  exact ⟨1-P,p.one_sub,compl h⟩

theorem crop (u : IsStarProjection A) (g : Near T A B δ) :
    Square.Close (108*δ) (T*A*B*A) (T*A*B) := by
  have h := Square.Close.rproj g u.one_sub
  rw [Matrix.mul_assoc _ A (1-A),show A*(1-A) = 0 by
    rw [mul_sub,mul_one,u.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at h
  exact Wire.skip (Wire.of_zero h)

theorem sandwich (p : IsStarProjection P) (q : IsStarProjection Q)
    (u : IsStarProjection A) (v : IsStarProjection B)
    (a : Square.Close (40*δ) (P*T) (T*A)) (b : Square.Close (40*δ) (Q*T) (T*B))
    (g : Near T A B δ) :
    Square.Close (228*δ) (P*Q*P*T) (T*A*B) := by
  have i := ((a.lproj q).lproj p)
  have j := (b.rproj u).lproj p
  have l := (a.rproj v).rproj u
  simp only [← Matrix.mul_assoc] at i j l
  exact (((i.trans j).trans l).trans (crop u g)).mono (by linarith)

theorem build (n : 0 ≤ δ) (u : IsStarProjection A) (v : IsStarProjection B)
    (a : Copy T A δ) (b : Copy T B δ) (g : Near T A B δ) :
    ∃ z, Meet T z A B (640*δ) := by
  obtain ⟨P,p,a⟩ := a
  obtain ⟨Q,q,b⟩ := b
  let H : M d := P*Q*P
  have h : IsHermitian H :=
    (matrixProjection_compression_bounds p q).1.isSelfAdjoint.isHermitian
  have s := sandwich p q u v a b g
  have t := matrixHalfProjection_isStarProjection H
  have f := matrixHalfProjection_compression_le p q
  obtain ⟨x,y⟩ := cut_squares h
  refine ⟨trit t p f,?_,?_,?_⟩
  · rw [trit_act]
    exact a.mono (by linarith)
  · have j := s.rproj v.one_sub
    rw [Matrix.mul_assoc _ T (1-B),Matrix.mul_assoc _ B (1-B),show B*(1-B) = 0 by
      rw [mul_sub,mul_one,v.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at j
    rw [trit_zero,Matrix.mul_assoc]
    exact (cut_norm t h x _).trans ((mul_le_mul_of_nonneg_left (Wire.of_zero j)
      (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))
  · have i := a.rproj v
    have j := s.rproj v
    rw [Matrix.mul_assoc _ B B,v.isIdempotentElem.eq] at j
    have l := i.trans j.symm
    have r : H*P = H := by rw [show H = P*Q*P from rfl,mul_assoc _ P P,p.isIdempotentElem.eq]
    have w : size ((1-H)*(P*(T*B))) ≤ 40*δ+228*δ := by
      rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc H P,r]
      simp only [← Matrix.mul_assoc]
      exact l
    have z : IsHermitian (1-H) := by
      rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]
    rw [trit_one,Matrix.mul_assoc,Matrix.mul_assoc]
    exact (cut_norm t.one_sub z y _).trans ((mul_le_mul_of_nonneg_left w
      (show (0:ℝ) ≤ 2 by norm_num)).trans (by linarith))

#print axioms build

end
end MIPStar.Connes.Clip
