import Connes.GapFormal.Reserved
import Connes.Dinur.BridgeHybrid.Group

/-! Dinur/paper/costexpose.tex, lem:exposed. Group the null outcome back
into the local alphabet. Its complement records the image after dilation. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeHybrid Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

/-- A projective measurement with a compatible image projector (lem:exposed). -/
structure Lens (A τ : Type) [Fintype A] [Fintype τ] [DecidableEq τ]
    extends Projectors A τ where
  cut : Op τ
  hermitian : cutᴴ = cut
  twice : cut * cut = cut
  commute : ∀ a, cut * E a = E a * cut

variable {ι τ A : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype A]

/-- Group the unused outcomes at one distinguished outcome (lem:exposed). -/
private def collapse [DecidableEq A] (a₀ : A) (P : Projectors (Option A) τ) : Lens A τ where
  toProjectors := group P (fun i => i.getD a₀)
  cut := 1 - P.E none
  hermitian := by rw [conjTranspose_sub,conjTranspose_one,proj_star]
  twice := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul,P.proj,
      sub_self,sub_zero]
  commute a := by
    let f := fun i : Option A => i.getD a₀
    let B := group P f
    have h : B.E a * P.E none = if f none = a then P.E none else 0 :=
      part_mul P f a none
    have h' := congrArg (fun T : Op τ => Tᴴ) h
    simp only [conjTranspose_mul,proj_star,apply_ite (fun T : Op τ => Tᴴ),
      conjTranspose_zero] at h'
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    exact congrArg ((B.E a) - ·) (h'.trans h.symm)

omit [Fintype ι] [DecidableEq ι] in
/-- Projecting the vector inserts one copy of the projection in its Gram matrix (lem:exposed). -/
private lemma cut_gram (P : Lens A τ) (V : Matrix τ ι ℂ) :
    gram (P.cut * V) = Vᴴ * P.cut * V := by
  rw [gram,conjTranspose_mul,P.hermitian,← Matrix.mul_assoc,
    Matrix.mul_assoc _ P.cut P.cut,P.twice]

/-- A dilation at each branch with the same ambient isometry. Every displacement has exactly its
original projected Gram (lem:exposed). -/
theorem realize [Nonempty A] (L : Dilation (Option A) τ τ)
    {F : Matrix τ ι ℂ} (R : RangeFactor F) (E : A → Op ι)
    (he : ∀ a, 0 ≤ E a) (ht : ∑ a, E a = gram F) :
    ∃ B : Lens A (Fin L.n),
      (∀ a, (L.W*F)ᴴ * B.E a * (L.W*F) = E a) ∧
      B.cut * (L.W*F) = L.W*F ∧
      ∀ D : Matrix τ ι ℂ, gram (B.cut * (L.W*D)) = gram (R.P * D) := by
  classical
  obtain ⟨P,hP⟩ := reserve_pvm R E L he ht
  let a₀ := Classical.arbitrary A
  let B := collapse a₀ P
  have h (i : Option A) : (L.W*F)ᴴ * P.E i * (L.W*F) = i.elim 0 E := by
    calc
      _ = Fᴴ * (L.Wᴴ * P.E i * L.W) * F := by
        simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hP,reserve_hit R E he ht]
  refine ⟨B,?_,?_,?_⟩
  · intro a
    change (L.W*F)ᴴ * part P (fun i => i.getD a₀) a * (L.W*F) = E a
    rw [part,Matrix.mul_sum,Matrix.sum_mul,Fintype.sum_option]
    simp only [apply_ite (fun X : Op (Fin L.n) => (L.W*F)ᴴ * X),
      apply_ite (fun X : Matrix ι (Fin L.n) ℂ => X * (L.W*F)),Matrix.mul_zero,Matrix.zero_mul,h,
      Option.elim_none,Option.elim_some,Option.getD_some,ite_self,zero_add]
    simp
  · have z : P.E none * (L.W * F) = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_mul,proj_star,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (P.E none),
        P.proj,h]
      rfl
    change (1 - P.E none) * (L.W * F) = _
    rw [Matrix.sub_mul,Matrix.one_mul,z,sub_zero]
  · intro D
    have k : L.Wᴴ * B.cut * L.W = R.P := by
      change L.Wᴴ * (1-P.E none) * L.W = _
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,L.iso,hP,reserve,sub_sub_cancel]
    rw [cut_gram,R.gram_range,← k]
    simp only [conjTranspose_mul,Matrix.mul_assoc]

#print axioms realize
end MIPStar.GapFormal.Image
