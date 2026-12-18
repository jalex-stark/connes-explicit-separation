import Connes.MatrixSupport.Signs
import Connes.Remedy.Interface
import Connes.GyzInterface

/-! RESET §1. An exact finite scalar average, with no choice of weights.
Each block uses a uniform signed permutation of its orthonormal basis. -/
namespace MIPStar.Connes.Reset
open MIPStar.Connes.MatrixSupport

open Matrix Finset AltPort
noncomputable section

abbrev Signs (α : Type) := (α → Bool) × Equiv.Perm α

variable {α : Type} [Fintype α] [DecidableEq α]

def entry (b : Bool) : ℂ := if b then 1 else -1

theorem pair (b : Bool) : entry b * entry b = 1 := by cases b <;> simp [entry]

theorem adj (b : Bool) : star (entry b) = entry b := by cases b <;> simp [entry]

def shuffle (s : Signs α) : Matrix α α ℂ :=
  Matrix.of fun i j => if i = s.2 j then entry (s.1 j) else 0

theorem initial (s : Signs α) : (shuffle s)ᴴ * shuffle s = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply,shuffle,of_apply,apply_ite (star : ℂ → ℂ),star_zero,
    adj,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,Equiv.apply_eq_iff_eq]
  by_cases h : i = j
  · subst j; simp [pair]
  · simp [h]

theorem final (s : Signs α) : shuffle s * (shuffle s)ᴴ = 1 := mul_eq_one_comm.mp (initial s)

theorem at_entry (A : Matrix α α ℂ) (s : Signs α) (i j : α) :
    ((shuffle s)ᴴ * A * shuffle s) i j =
      entry (s.1 i) * A (s.2 i) (s.2 j) * entry (s.1 j) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,shuffle,of_apply,apply_ite (star : ℂ → ℂ),
    star_zero,adj,ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]

def mixed (A : Matrix α α ℂ) := ∑ s : Signs α, (shuffle s)ᴴ * A * shuffle s

theorem cancel (A : Matrix α α ℂ) (i j : α) (h : i ≠ j) : mixed A i j = 0 := by
  rw [mixed,Matrix.sum_apply]
  let v (s : Signs α) := entry (s.1 i) * A (s.2 i) (s.2 j) * entry (s.1 j)
  simp only [at_entry]
  have f : (∑ s, v s) = -∑ s, v s := by
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.prodCongr (finiteSignFlip i) (Equiv.refl _))
    intro s
    change v s = -v (finiteSignFlip i s.1,s.2)
    simp only [v,finiteSignFlip_same,finiteSignFlip_other i j h.symm]
    cases s.1 i <;> cases s.1 j <;> simp [entry]
  have g : (2:ℂ) * ∑ s, v s = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact f
  exact (mul_eq_zero.mp g).resolve_left (by norm_num)

theorem constant (A : Matrix α α ℂ) (i j : α) : mixed A i i = mixed A j j := by
  have f (x : α) : mixed A x x = ∑ s : Signs α, A (s.2 x) (s.2 x) := by
    rw [mixed,Matrix.sum_apply]
    apply sum_congr rfl
    intro s _
    rw [at_entry,mul_right_comm,pair,one_mul]
  rw [f,f]
  apply Fintype.sum_equiv
    (Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight (Equiv.swap i j)))
  intro s
  change _ = A (s.2 (Equiv.swap i j j)) (s.2 (Equiv.swap i j j))
  rw [Equiv.swap_apply_right]

theorem scalar {A : Matrix α α ℂ} (h : Aᴴ = A) :
    ∃ c : ℝ, mixed A = c • (1 : Matrix α α ℂ) := by
  cases isEmpty_or_nonempty α with
  | inl e => exact ⟨0,Subsingleton.elim _ _⟩
  | inr e =>
    obtain ⟨i⟩ := e
    have k : (mixed A)ᴴ = mixed A := by
      simp only [mixed,conjTranspose_sum,conjTranspose_mul,conjTranspose_conjTranspose,
        h,Matrix.mul_assoc]
    have g : star (mixed A i i) = mixed A i i := congrFun (congrFun k i) i
    refine ⟨(mixed A i i).re,?_⟩
    ext j l
    by_cases t : j = l
    · subst l
      rw [constant A j i,Matrix.smul_apply,Matrix.one_apply_eq,Complex.real_smul, mul_one]
      apply Complex.ext
      · simp
      · have z := congrArg Complex.im g
        simp at z
        simp
        linarith
    · rw [cancel A j l t,Matrix.smul_apply,Matrix.one_apply_ne t,smul_zero]

#print axioms scalar
end
end MIPStar.Connes.Reset
