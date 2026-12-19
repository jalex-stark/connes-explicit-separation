import Connes.Phase3Small.LoftRead
import Connes.ClipHalf

/-! Two complementary conditional sign tests give a Hermitian mirror.
Rounding that mirror costs a factor two because the two cut estimates
act on orthogonal blocks. -/
namespace MIPStar.Connes.Phase3Small.Ivy
open Square Matrix AltPort Weft
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b c : ℝ}
    {A H : M d} {B C E F : M k}

def single (d : ℕ) : Meter Unit d where
  P _ := 1
  ok := ⟨by simp,by simp,by simp,by simp⟩

def pair (p : IsStarProjection A) : Meter Bool d where
  P x := if x then A else 1-A
  ok := by
    constructor
    · intro x
      cases x
      · exact p.one_sub.isSelfAdjoint.isHermitian.eq
      · exact p.isSelfAdjoint.isHermitian.eq
    · intro x
      cases x
      · exact p.one_sub.isIdempotentElem.eq
      · exact p.isIdempotentElem.eq
    · intro x y n
      cases x <;> cases y
      · exact False.elim (n rfl)
      · simp [Matrix.sub_mul,p.isIdempotentElem.eq]
      · simp [Matrix.mul_sub,p.isIdempotentElem.eq]
      · exact False.elim (n rfl)
    · simp

theorem round (q : Meter Bool k) (h : IsHermitian H)
    (e : Square.Close a (H*T) (T*q.P true)) :
    ∃ p : Meter Bool d, Square.Close (2*a) (p.P true*T) (T*q.P true) := by
  let p := pair (matrixHalfProjection_isStarProjection H)
  obtain ⟨u,v⟩ := Clip.cut_squares h
  let X := H*T-T*q.P true
  have mass := Mux.mass (single d) q X
  simp only [Fintype.sum_bool,Fintype.sum_unique,single,Matrix.one_mul] at mass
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
  refine ⟨p,(sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity : 0 ≤ 2*a)).mp ?_⟩
  rw [Phase3Gap.split_norm,Bool.not_true]
  have z : size X^2 ≤ a^2 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) e 2
  linarith only [mass,z,pow_le_pow_left₀ (rectHSNorm_nonneg _ _) i 2,
     pow_le_pow_left₀ (rectHSNorm_nonneg _ _) j 2]

theorem joined (p : Meter Bool d) (he : IsHermitian (B*E)) (hf : IsHermitian (C*F))
    (key : Square.Close a (T*B) (T*(1-C)))
    (f : Square.Close b (p.P true*(T*B)) (T*B*E))
    (g : Square.Close c (p.P true*(T*C)) (T*C*F)) :
    ∃ q : Meter Bool k, Square.Close (2*(a+(b+c))) (p.P true*T) (T*q.P true) := by
  let Z := B*E+C*F
  have hz : IsHermitian Z := he.add hf
  have u : Square.Close (a+(b+c)) (p.P true*T) (T*Z) := by
    have h := key.symm.lproj (p.proj true)
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub] at h
    have i := h.add (Square.Close.refl (p.P true*(T*C)))
    rw [add_zero,sub_add_cancel] at i
    unfold Z
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact i.trans (f.add g)
  have v : Square.Close (a+(b+c)) (Z*Tᴴ) (Tᴴ*p.P true) := by
    rw [Square.Close,← Sweep.adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
       conjTranspose_conjTranspose,hz.eq,p.ok.adj]
    exact u.symm
  obtain ⟨q,r⟩ := round p hz v
  refine ⟨q,?_⟩
  rw [Square.Close,← Sweep.adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    p.ok.adj,q.ok.adj]
  exact r.symm

#print axioms round
#print axioms joined
end
end MIPStar.Connes.Phase3Small.Ivy
