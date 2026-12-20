import Connes.GapFormal.Range
import Connes.Dinur.BridgePVM.Refine

/-! Dinur/paper/costexpose.tex, lem:exposed. Reserve one extra outcome for
the orthogonal complement before projective dilation. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι τ A : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  {F : Matrix τ ι ℂ} (R : RangeFactor F) (E : A → Op ι)

omit [DecidableEq τ] in
/-- The range inverse recovers the original kernel form (lem:exposed). -/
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

/-- Effects supported in the image, plus one exactly complementary effect (lem:exposed). -/
def reserve : Option A → Op τ
  | none => 1 - R.P
  | some a => R.Hᴴ * E a * R.H

variable [Fintype A] (he : ∀ a, 0 ≤ E a) (ht : ∑ a, E a = gram F)

include he in
omit [Fintype A] [DecidableEq ι] in
/-- Every reserved effect, including the complement, is positive (lem:exposed). -/
lemma reserve_nn (a : Option A) : 0 ≤ reserve R E a := by
  cases a with
  | none => exact R.complement_pos
  | some a => exact ((he a).posSemidef.conjTranspose_mul_mul_same R.H).nonneg

include ht in
omit [DecidableEq ι] in
/-- The additional outcome completes the lifted effects to a measurement (lem:exposed). -/
lemma reserve_sum : ∑ a, reserve R E a = 1 := by
  rw [Fintype.sum_option]
  simp only [reserve,← Matrix.sum_mul,← Matrix.mul_sum,ht,R.HGram,sub_add_cancel]

include he ht in
/-- Pulling back recovers each old effect and annihilates the extra outcome (lem:exposed). -/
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
/-- A single ambient dilation dimension works for all original maps (lem:exposed). -/
theorem reserve_pvm (L : Dilation (Option A) τ τ) (he : ∀ a, 0 ≤ E a)
    (ht : ∑ a, E a = gram F) :
    ∃ P : Projectors (Option A) (Fin L.n), ∀ a, L.Wᴴ * P.E a * L.W = reserve R E a := by
  obtain ⟨P,h⟩ := L.refine 1 (reserve R E) (reserve_nn R E he)
    ((reserve_sum R E ht).trans (by simp [gram]))
  exact ⟨P,by simpa only [Matrix.mul_one] using h⟩

#print axioms reserve_hit
#print axioms reserve_pvm
end MIPStar.GapFormal.Image
