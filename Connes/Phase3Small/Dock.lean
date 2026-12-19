import Connes.Phase3Small.FernRead

/-! Two old masked columns, each with a full old representative on
Alice, allow an extra virtual representative for their joint sign.
The same rounded observable handles both masks. -/
namespace MIPStar.Connes.Phase3Small.Dock
open Square Matrix AltPort Weft
open Mux (Meter)
open Ivy (single pair)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ}
    {H : M d} {B C E F : M k}

def project (H : M d) : Meter Bool d := pair (matrixHalfProjection_isStarProjection H)

theorem round (q : Meter Bool k) (h : IsHermitian H)
    (e : Square.Close a (H*T) (T*q.P true)) :
    Square.Close (2*a) ((project H).P true*T) (T*q.P true) := by
  let p := pair (matrixHalfProjection_isStarProjection H)
  obtain ⟨u,v⟩ := Clip.cut_squares h
  let X := H*T-T*q.P true
  have mass := Mux.mass (single d) q X
  simp only [Fintype.sum_bool,Fintype.sum_unique,Ivy.single,Matrix.one_mul] at mass
  have i : size (p.P true*T*q.P false) ≤ 2*size (X*q.P false) := by
    unfold X
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      q.ok.orth true false (by decide),Matrix.mul_zero,sub_zero]
    exact Clip.cut_norm (p.proj true) h u _
  have j : size (p.P false*T*q.P true) ≤ 2*size (X*q.P true) := by
    unfold X
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
      q.ok.idem,← neg_sub,size_neg]
    rw [show T*q.P true-H*(T*q.P true)=(1-H)*(T*q.P true) by rw [Matrix.sub_mul,Matrix.one_mul]]
    exact Clip.cut_norm (p.proj false) (show IsHermitian (1-H) by
      rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]) v _
  have ha : 0 ≤ a := (rectHSNorm_nonneg _ _).trans e
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity : 0 ≤ 2*a)).mp
  change size (p.P true*T - T*q.P true)^2 ≤ _
  rw [Phase3Gap.split_norm,Bool.not_true]
  have z : size X^2 ≤ a^2 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) e 2
  linarith only [mass,z,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) i 2,
     pow_le_pow_left₀ (rectHSNorm_nonneg _ _) j 2]

variable (p u v : Meter Bool d) (q : Meter Bool k)

def block (b : Bool) : M d :=
  p.P b * u.P true * p.P b + p.P (!b) * v.P true * p.P (!b)

theorem herm (b : Bool) : IsHermitian (block p u v b) := by
  simp only [IsHermitian,block,conjTranspose_add,conjTranspose_mul,p.ok.adj,
    u.ok.adj,v.ok.adj,Matrix.mul_assoc]

theorem on_bit (b : Bool) : block p u v b * p.P b = p.P b * u.P true * p.P b := by
  rw [block,Matrix.add_mul,Matrix.mul_assoc _ (p.P b),p.ok.idem,
    Matrix.mul_assoc _ (p.P (!b)),p.ok.orth _ _ (by cases b <;> decide),
    Matrix.mul_zero, add_zero]

theorem combine (b' : Bool) (a0 : IsStarProjection B)
    (r : B*q.P true=q.P true*B)
    (f : Square.Close a (p.P b'*T) (T*B))
    (g : Square.Close b (u.P true*T) (T*q.P true)) :
    Square.Close (2*(a+a+b+a)) ((project (block p u v b')).P true*(T*B)) (T*B*q.P true) := by
  refine round q (herm _ _ _ _) ?_
  have i := f.rproj a0
  rw [Matrix.mul_assoc T,a0.isIdempotentElem.eq,Matrix.mul_assoc] at i
  have j : Square.Close a (p.P (!b')*(T*B)) 0 := by
    rw [Phase3Gap.complement p b',Matrix.sub_mul,Matrix.one_mul,Square.Close,sub_zero]
    exact i.symm
  have x := (i.lproj (u.proj true)).lproj (p.proj b')
  have y := (g.rproj a0).lproj (p.proj b')
  rw [Matrix.mul_assoc (u.P true), Matrix.mul_assoc T,← r,← Matrix.mul_assoc T] at y
  have z := i.rproj (q.proj true)
  rw [Matrix.mul_assoc (p.P b')] at z
  have h := (j.lproj (v.proj true)).lproj (p.proj (!b'))
  rw [Matrix.mul_zero,Matrix.mul_zero] at h
  have e := ((x.trans y).trans z).add h
  rw [add_zero] at e
  simp only [block,Matrix.add_mul,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at e
  exact e.mono (by ring_nf; exact le_rfl)

theorem exchange : block p u v true = block p v u false := by
  simp only [block,Bool.not_true,Bool.not_false,add_comm]

#print axioms round
#print axioms combine
end
end MIPStar.Connes.Phase3Small.Dock
