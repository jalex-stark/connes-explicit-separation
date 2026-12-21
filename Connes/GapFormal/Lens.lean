import Connes.Dinur.BridgeHybrid.Group
import Connes.Dinur.BridgeLift.Spectral
import Connes.Dinur.BridgePVM.Refine

/-! Dinur/paper/costexpose.tex, the common map. A left inverse on the support
is enough. No positivity away from zero is assumed (sec:expose). -/
noncomputable section
namespace MIPStar.GapFormal.Image

section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Factor the image projector through the original map. -/
structure RangeFactor (F : Matrix τ ι ℂ) where
  H : Matrix ι τ ℂ
  hermitian : (F*H)ᴴ = F*H
  hit : F*H*F = F

omit [DecidableEq τ] in
/-- Construct a self-adjoint generalized inverse on the support. -/
private lemma pinverse {X : Op ι} (h : 0 ≤ X) :
    ∃ U : Op ι, Uᴴ = U ∧ X*U*X = X := by
  refine ⟨act h (fun i => (eig h i)⁻¹),act_hermitian ..,?_⟩
  have e : eig h * (fun i => (eig h i)⁻¹) * eig h = eig h := by
    funext i
    change eig h i * (eig h i)⁻¹ * eig h i = _
    by_cases he : eig h i = 0
    · rw [he,zero_mul,zero_mul]
    · rw [mul_inv_cancel₀ he,one_mul]
  have t := congrArg (act h) e
  rwa [map_mul,map_mul,act_eig] at t

omit [DecidableEq τ] in
/-- A support inverse yields a range factor even for a singular map. -/
theorem range_factor (F : Matrix τ ι ℂ) : Nonempty (RangeFactor F) := by
  obtain ⟨U,hU,h⟩ := pinverse (posSemidef_conjTranspose_mul_self F).nonneg
  let H := U * Fᴴ
  have hP : (F*H)ᴴ = F*H := by
    simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,hU,Matrix.mul_assoc]
  have hm : Fᴴ * (F*H*F) = Fᴴ*F := by
    unfold H
    simpa only [Matrix.mul_assoc] using h
  refine ⟨⟨H,hP,?_⟩⟩
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  have he : Fᴴ * (F*H*F - F) = 0 := by rw [Matrix.mul_sub,hm,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,he]
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ,he,
    Matrix.mul_zero,Matrix.mul_zero,sub_self]

namespace RangeFactor
variable {F : Matrix τ ι ℂ} (R : RangeFactor F)

/-- Orthogonal projection onto the range of the original map. -/
def P : Op τ := F*R.H

omit [DecidableEq ι] [DecidableEq τ] in
/-- The range projection is self-adjoint. -/
lemma starP : R.Pᴴ = R.P := R.hermitian

omit [DecidableEq ι] [DecidableEq τ] in
/-- The range projection is idempotent. -/
lemma idempotent : R.P * R.P = R.P := by
  change R.P * (F*R.H) = F * R.H
  rw [← Matrix.mul_assoc,show R.P * F = F from R.hit]

omit [DecidableEq ι] [DecidableEq τ] in
/-- Pulling the original Gram matrix through the support inverse gives the projection. -/
lemma HGram : R.Hᴴ * gram F * R.H = R.P := by
  have h : R.Pᴴ * R.P = R.P := by rw [R.starP,R.idempotent]
  simpa only [P,gram,conjTranspose_mul,Matrix.mul_assoc] using h

omit [DecidableEq ι] [DecidableEq τ] in
/-- Express a projected Gram matrix with one projection between the two factors. -/
lemma gram_range (D : Matrix τ ι ℂ) :
    gram (R.P * D) = Dᴴ * R.P * D := by
  simp only [gram,conjTranspose_mul,R.starP,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.P R.P,R.idempotent]

omit [DecidableEq ι] in
/-- The complement of the range projection is positive. -/
lemma complement_pos : 0 ≤ (1:Op τ) - R.P := by
  have h := (posSemidef_conjTranspose_mul_self ((1:Op τ)-R.P)).nonneg
  simpa only [conjTranspose_sub,conjTranspose_one,R.starP,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,R.idempotent,sub_self,sub_zero] using h

end RangeFactor

end

/-! Dinur/paper/costexpose.tex, lem:exposed. Reserve one extra outcome for
the orthogonal complement before projective dilation. -/
section
open Connes.Dinur.Bridge Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι τ A : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {F : Matrix τ ι ℂ} (R : RangeFactor F) (E : A → Op ι)

omit [DecidableEq τ] in
/-- The range inverse recovers the original kernel form. -/
private lemma kernel {X : Op ι} (hx : 0 ≤ X) (hu : X ≤ gram F) :
    Fᴴ * (R.Hᴴ * X * R.H) * F = X := by
  obtain ⟨B,hB⟩ : ∃ B : Op ι, X = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  let U := R.H*F-1
  have hz : F*U = 0 := by
    unfold U
    rw [Matrix.mul_sub,← Matrix.mul_assoc,
      R.hit,Matrix.mul_one,sub_self]
  have h : Uᴴ * X * U ≤ Uᴴ * gram F * U := star_left_conjugate_le_conjugate hu U
  have h₀ : (B * U)ᴴ * (B * U) ≤ (F * U)ᴴ * (F * U) := by
    simpa only [hB,gram,conjTranspose_mul,Matrix.mul_assoc] using h
  rw [hz,Matrix.mul_zero] at h₀
  have h₁ := Matrix.conjTranspose_mul_self_eq_zero.mp
    (le_antisymm h₀ (posSemidef_conjTranspose_mul_self _).nonneg)
  change B * (R.H * F - 1) = 0 at h₁
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at h₁
  calc
    _ = (B * (R.H * F))ᴴ * (B * (R.H * F)) := by
      simp only [hB,conjTranspose_mul,Matrix.mul_assoc]
    _ = X := by rw [h₁,hB]

/-- Effects supported in the image, plus one exactly complementary effect. -/
def reserve : Option A → Op τ
  | none => 1 - R.P
  | some a => R.Hᴴ * E a * R.H

variable [Fintype A] (he : ∀ a, 0 ≤ E a) (ht : ∑ a, E a = gram F)

include he in
omit [Fintype A] [DecidableEq ι] in
/-- Every reserved effect, including the complement, is positive. -/
lemma reserve_nn (a : Option A) : 0 ≤ reserve R E a := by
  cases a with
  | none => exact R.complement_pos
  | some a => exact ((he a).posSemidef.conjTranspose_mul_mul_same R.H).nonneg

include ht in
omit [DecidableEq ι] in
/-- The additional outcome completes the lifted effects to a measurement. -/
lemma reserve_sum : ∑ a, reserve R E a = 1 := by
  rw [Fintype.sum_option]
  simp only [reserve,← Matrix.sum_mul,← Matrix.mul_sum,ht,R.HGram,sub_add_cancel]

include he ht in
/-- Pulling back recovers each old effect and annihilates the extra outcome. -/
lemma reserve_hit (a : Option A) :
    Fᴴ * reserve R E a * F = a.elim 0 E := by
  cases a with
  | none =>
    rw [reserve,Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,
      show R.P * F = F from R.hit,sub_self,Matrix.mul_zero]
    rfl
  | some a =>
    exact kernel R (he a) ((single_le_sum (fun i _ => he i) (mem_univ a)).trans_eq ht)

omit [DecidableEq ι] in
/-- A single ambient dilation dimension works for all original maps. -/
theorem reserve_pvm (L : Dilation (Option A) τ τ) (he : ∀ a, 0 ≤ E a)
    (ht : ∑ a, E a = gram F) :
    ∃ P : Projectors (Option A) (Fin L.n), ∀ a, L.Wᴴ * P.E a * L.W = reserve R E a := by
  obtain ⟨P,h⟩ := L.refine 1 (reserve R E) (reserve_nn R E he)
    ((reserve_sum R E ht).trans (by simp [gram]))
  exact ⟨P,by simpa only [Matrix.mul_one] using h⟩

end

/-! Group the null outcome back
into the local alphabet. Its complement records the image after dilation. -/
open Connes.Dinur.Bridge Connes.Dinur.BridgeHybrid Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

/-- A projective measurement with a compatible image projector. -/
structure Lens (A τ : Type) [Fintype A] [Fintype τ] [DecidableEq τ]
    extends Projectors A τ where
  cut : Op τ
  hermitian : cutᴴ = cut
  twice : cut * cut = cut
  commute : ∀ a, cut * E a = E a * cut

variable {ι τ A : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype A]

/-- Group the unused outcomes at one distinguished outcome. -/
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
/-- Projecting the vector inserts one copy of the projection in its Gram matrix. -/
private lemma cut_gram (P : Lens A τ) (V : Matrix τ ι ℂ) :
    gram (P.cut * V) = Vᴴ * P.cut * V := by
  rw [gram,conjTranspose_mul,P.hermitian,← Matrix.mul_assoc,
    Matrix.mul_assoc _ P.cut P.cut,P.twice]

/-- A dilation at each branch with the same ambient isometry. Every displacement has exactly its
original projected Gram. -/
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

end MIPStar.GapFormal.Image
