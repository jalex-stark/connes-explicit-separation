import Connes.Phase3Small.Sweep

namespace MIPStar.Connes.Phase3Small.Sweep
open Square Matrix AltPort
open Mux (Meter)
open Phase3Gap (split_norm)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {A B : M k}
    (p q : Meter Bool d)

theorem polar (u : IsStarProjection A)
    (h : Square.Close a (p.P true*T) (T*A)) :
    size (p.P false * matrixRectAbs Tᴴ * p.P true) ≤ a := by
  let P := p.P true
  let D := matrixRectAbs Tᴴ
  have v := Cut.weighted_comm T (Clip.reflect (p.proj true)) (Clip.reflect u)
  have l : D*(Clip.reflect (p.proj true)).val-(Clip.reflect (p.proj true)).val*D =
      (P*D-D*P)+(P*D-D*P) := by
    simp only [P,Clip.reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    abel
  have r : (Clip.reflect (p.proj true)).val*T-T*(Clip.reflect u).val =
      (T*A-P*T)+(T*A-P*T) := by
    simp only [P,Clip.reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    abel
  change size (D*(Clip.reflect (p.proj true)).val-(Clip.reflect (p.proj true)).val*D) ≤
    Real.sqrt 2 * size ((Clip.reflect (p.proj true)).val*T-T*(Clip.reflect u).val) at v
  rw [l,r,Clip.twice,Clip.twice] at v
  have z : size (P*D-D*P) ≤ Real.sqrt 2 * size (T*A-P*T) := by linarith only [v]
  have sq := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) z 2
  have eq : size (p.P true*D*p.P false) = size (p.P false*D*p.P true) := by
    rw [← adj (p.P true*D*p.P false),conjTranspose_mul,conjTranspose_mul,
      p.ok.adj,p.ok.adj,(matrixRectAbs_isHermitian Tᴴ).eq,Matrix.mul_assoc]
  unfold P at sq
  rw [split_norm,Bool.not_true,eq,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at sq
  apply le_trans _ h.symm
  exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp (by linarith only [sq])

theorem reverse (u : IsStarProjection A) (v : IsStarProjection B)
    (f : Square.Close a (p.P true*T) (T*A)) (g : Square.Close b (q.P true*T) (T*B))
    (z : size (p.P false*q.P true*p.P true*T) ≤ c) :
    size (p.P true*q.P true*p.P false*T) ≤ c+a+b := by
  let D := matrixRectAbs Tᴴ
  let Z := p.P false*q.P true*p.P true
  have hd : Dᴴ = D := (matrixRectAbs_isHermitian _).eq
  have qa := correct p q D hd
  have qb : size (p.P false*(D*q.P true-q.P true*D)*p.P true) ≤ b := by
    have t := polar q v g
    let E := q.P true*D-D*q.P true
    have eq : size (q.P true*D*q.P false) = size (q.P false*D*q.P true) := by
      rw [← adj (q.P true*D*q.P false),conjTranspose_mul,conjTranspose_mul,
        q.ok.adj,q.ok.adj,hd,Matrix.mul_assoc]
    have mass : size E^2 = 2 * size (q.P false*D*q.P true)^2 := by
      unfold E
      rw [split_norm,Bool.not_true,eq]
      ring
    have ea : Eᴴ = -E := by
      unfold E
      rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,q.ok.adj,
          hd,neg_sub]
    have fi : size (p.P true*E*p.P false) = size (p.P false*E*p.P true) := by
      rw [← adj (p.P true*E*p.P false),conjTranspose_mul,conjTranspose_mul,
         p.ok.adj,p.ok.adj,ea,Matrix.neg_mul,Matrix.mul_neg,size_neg,Matrix.mul_assoc]
    rw [← Mux.mass p p E] at mass
    simp only [Fintype.sum_bool,fi] at mass
    rw [← neg_sub,Matrix.mul_neg,Matrix.neg_mul,size_neg]
    apply le_trans _ t
    exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp (by
      linarith only [mass,sq_nonneg (size (p.P true*E*p.P true)),
        sq_nonneg (size (p.P false*E*p.P false))])
  have l : size (D*Z-Z*D) ≤ a+b := by
    have s := Square.size_sub_le (D*Z-Z*D-p.P false*(D*q.P true-q.P true*D)*p.P true)
        (-(p.P false*(D*q.P true-q.P true*D)*p.P true))
    rw [sub_neg_eq_add,sub_add_cancel,size_neg] at s
    exact s.trans (add_le_add (qa.trans (polar p u f)) qb)
  have h : size (Z*D) ≤ c := by rw [size,Cut.weighted_norm]; exact z
  have r : size (D*Z) ≤ c+a+b := by
    apply Square.Close.bound l |>.trans
    linarith only [h]
  rw [← adj (D*Z),conjTranspose_mul,hd] at r
  unfold Z at r
  rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj,p.ok.adj,q.ok.adj,
    ← Matrix.mul_assoc,size,Cut.weighted_norm] at r
  exact r

#print axioms polar
#print axioms reverse
end
end MIPStar.Connes.Phase3Small.Sweep
