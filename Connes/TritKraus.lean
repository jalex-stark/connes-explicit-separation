module

public import Connes.TritPad

@[expose] public section
/-! TRIT §4. Each sequence of two projective tests defines a POVM in
the original tensor model. No commutation within either lab is used. -/
namespace MIPStar.Connes.Trit

open Matrix Square
open scoped ComplexOrder
noncomputable section

variable {d k : ℕ}

def leftIndex (j : J) : K × K ≃ I :=
  Equiv.ofBijective (fun t => label j t.1 t.2) (by
    constructor
    · rintro ⟨p,i⟩ ⟨q,l⟩ e
      exact Prod.ext (label_inj j p i q l e).1 (label_inj j p i q l e).2
    · intro a
      obtain ⟨p,i,h⟩ := label_onto j a
      exact ⟨(p,i),h⟩)

def rightIndex (c : Option J) : K × K ≃ I :=
  Equiv.ofBijective (fun t => box c t.1 t.2) (by
    constructor
    · rintro ⟨p,i⟩ ⟨q,l⟩ e
      exact Prod.ext (box_inj c p i q l e).1 (box_inj c p i q l e).2
    · intro a
      obtain ⟨p,i,h⟩ := box_onto c a
      exact ⟨(p,i),h⟩)

theorem pick_star {U : M d} (h : IsStarProjection U) (p : K) :
    (pick U p)ᴴ = pick U p := (pick_mul U h p).2

theorem pair_gram {U : M d} (h : IsStarProjection U) :
    ∑ p, (pick U p)ᴴ * pick U p = 1 := by
  have t (p : K) : (pick U p)ᴴ * pick U p = pick U p := by
    rw [pick_star h]
    exact (pick_mul U h p).1
  rw [Fin.sum_univ_two,t,t,pick_sum]

theorem sequential {U : M d} {V : K → M d} (u : IsStarProjection U)
    (v : ∀ p, IsStarProjection (V p)) :
    ∑ t : K × K, (pick (V t.1) t.2*pick U t.1)ᴴ*(pick (V t.1) t.2*pick U t.1) = 1 := by
  rw [Fintype.sum_prod_type,← pair_gram u]
  refine Finset.sum_congr rfl ?_
  intro p _
  simp only [conjTranspose_mul,← Matrix.mul_assoc]
  rw [← Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc]
  rw [← Matrix.mul_sum,pair_gram (v p),Matrix.mul_one]

theorem transpose_proj {U : M d} (h : IsStarProjection U) : IsStarProjection Uᵀ := by
  constructor
  · change Uᵀ * Uᵀ = Uᵀ
    rw [← transpose_mul,show U*U = U from h.1]
  · change (Uᴴ)ᵀ = Uᵀ
    rw [show Uᴴ = U from h.2]

theorem pick_transpose (U : M d) (p : K) : (pick U p)ᵀ = pick Uᵀ p := by
  simp [pick,apply_ite Matrix.transpose]

theorem right_sequence {U : M d} {V : K → M d} (u : IsStarProjection U)
    (v : ∀ p, IsStarProjection (V p)) :
    ∑ t : K × K, ((pick U t.1*pick (V t.1) t.2)ᵀ)ᴴ*(pick U t.1*pick (V t.1) t.2)ᵀ = 1 := by
  simp only [transpose_mul,pick_transpose]
  have k := sequential (U := Uᵀ) (V := fun p => (V p)ᵀ)
    (transpose_proj u) (fun p => transpose_proj (v p))
  exact k

/-- Kraus operators indexed by a two-step decision, relabelled by a bijection. -/
def gram (e : K × K ≃ I) (f : K × K → M d) (h : ∑ t, (f t)ᴴ*f t = 1) :
    POVM I (Fin d) where
  E a := (f (e.symm a))ᴴ*f (e.symm a)
  posSemidef _ := Matrix.posSemidef_conjTranspose_mul_self _
  sum_eq_one := (e.symm.sum_comp (fun t => (f t)ᴴ*f t)).trans h

theorem gram_at (e : K × K ≃ I) (f : K × K → M d) (h : ∑ t, (f t)ᴴ*f t = 1)
    (t : K × K) : (gram e f h).E (e t) = (f t)ᴴ*f t := by
  simp only [gram,Equiv.symm_apply_apply]

def vec (T : Rect d k) (u : Fin d × Fin k) : ℂ := T u.1 u.2

theorem normalized {T : Rect d k} (h : size T = 1) : star (vec T) ⬝ᵥ vec T = 1 := by
  apply Complex.ext
  · unfold size at h
    rw [← Dilate.rect_norm,show Dilate.rect (vec T) = T from rfl,h,one_pow,Complex.one_re]
  · simp only [dotProduct,Complex.im_sum,Pi.star_apply,RCLike.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,
      Complex.ofReal_im,Complex.one_im,Finset.sum_const_zero]

#print axioms normalized
#print axioms right_sequence
#print axioms gram

end
end MIPStar.Connes.Trit
