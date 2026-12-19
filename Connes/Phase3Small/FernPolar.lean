import Connes.Phase3Small.SweepPrice

/-! Exchange the two corners using any unitary partner of the first
sign, including a product across two different columns. -/

namespace MIPStar.Connes.Phase3Small.Fern
open Phase3Small.Sweep
open Square Matrix AltPort
open Mux (Meter)
open Phase3Gap (split_norm)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ} {A B : M k}
    (p q : Meter Bool d)

theorem mirror_turn {W : U k}
    (h : Step a T T (Clip.reflect (p.proj true)) W) :
    size (p.P false * matrixRectAbs Tᴴ * p.P true) ≤ a/2 := by
  let P := p.P true
  let D := matrixRectAbs Tᴴ
  have v := Cut.weighted_comm T (Clip.reflect (p.proj true)) W
  have l : D*(Clip.reflect (p.proj true)).val-(Clip.reflect (p.proj true)).val*D =
      (P*D-D*P)+(P*D-D*P) := by
    simp only [P,Clip.reflect,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_one,Matrix.mul_add,Matrix.add_mul]
    abel
  have r : size ((Clip.reflect (p.proj true)).val*T-T*W.val) ≤ a := h
  change size (D*(Clip.reflect (p.proj true)).val-(Clip.reflect (p.proj true)).val*D) ≤
    Real.sqrt 2 * size ((Clip.reflect (p.proj true)).val*T-T*W.val) at v
  rw [l,Clip.twice] at v
  have z : size (P*D-D*P) ≤ Real.sqrt 2 * (a/2) := by
    have t := mul_le_mul_of_nonneg_left r (Real.sqrt_nonneg 2)
    linarith only [v,t,rectHSNorm_nonneg 1 (P*D-D*P)]
  have sq := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) z 2
  have eq : size (p.P true*D*p.P false) = size (p.P false*D*p.P true) := by
    rw [← adj (p.P true*D*p.P false),conjTranspose_mul,conjTranspose_mul,
      p.ok.adj,p.ok.adj,(matrixRectAbs_isHermitian Tᴴ).eq,Matrix.mul_assoc]
  unfold P at sq
  rw [split_norm,Bool.not_true,eq,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at sq
  exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (div_nonneg ((rectHSNorm_nonneg _ _).trans r) (by norm_num))).mp (by linarith only [sq])

theorem other {W : U k} (v : IsStarProjection B)
    (f : Step a T T (Clip.reflect (p.proj true)) W) (g : Square.Close b (q.P true*T) (T*B))
    (z : size (p.P true*q.P true*p.P false*T) ≤ c) :
    size (p.P false*q.P true*p.P true*T) ≤ c+a/2+b := by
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
  have l : size (D*Z-Z*D) ≤ a/2+b := by
    have s := Square.size_sub_le (D*Z-Z*D-p.P false*(D*q.P true-q.P true*D)*p.P true)
        (-(p.P false*(D*q.P true-q.P true*D)*p.P true))
    rw [sub_neg_eq_add,sub_add_cancel,size_neg] at s
    exact s.trans (add_le_add (qa.trans (mirror_turn p f)) qb)
  have h : size (D*Z) ≤ c := by
    rw [← adj (D*Z),conjTranspose_mul,hd]
    unfold Z
    rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj,p.ok.adj,q.ok.adj,
      ← Matrix.mul_assoc,size,Cut.weighted_norm]
    exact z
  have r : size (Z*D) ≤ c+a/2+b := by
    have w : Square.Close (a/2+b) (D*Z) (Z*D) := l
    exact w.symm.bound.trans (by linarith only [h])
  rw [size,Cut.weighted_norm] at r
  exact r

#print axioms mirror_turn
#print axioms other
end
end MIPStar.Connes.Phase3Small.Fern
