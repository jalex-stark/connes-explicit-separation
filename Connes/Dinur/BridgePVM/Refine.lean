import Connes.Dinur.Bridge
import Connes.Dinur.BridgePVM.Reflect
import Connes.Dinur.BridgePVM.Coordinates

/-! Finite projective refinements on a single fixed enlargement.

Use the output T ⊕ (A × ι), numbered by Fin n. The input is always placed
on the left. For each refinement, stack its Gram factors on the right.
A single reflection exchanges the two factorizations, so measuring the
outcome labels in the reflected basis pulls back to the specified effects.
-/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgePVM

open MIPStar.Connes.Dinur.Bridge Matrix
open scoped MatrixOrder

section Pack
variable {A ι T τ m n : Type} [Fintype A] [Fintype ι] [Fintype T] [Fintype τ]
variable (e : τ ≃ T ⊕ (A × ι))

private def pack (L : Matrix T m ℂ) (R : A → Matrix ι m ℂ) : Matrix τ m ℂ :=
  Matrix.of fun j i => Sum.elim (fun t => L t i) (fun z => R z.1 z.2 i) (e j)

private theorem pack_inner (L : Matrix T m ℂ) (R : A → Matrix ι m ℂ)
    (L' : Matrix T n ℂ) (R' : A → Matrix ι n ℂ) :
    (pack e L R)ᴴ * pack e L' R' = Lᴴ * L' + ∑ a, (R a)ᴴ * R' a := by
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, pack, Matrix.sum_apply, Matrix.mul_apply]

private def outcome (a₀ : A) (j : τ) : A := Sum.elim (fun _ => a₀) Prod.fst (e j)

private theorem pack_outcome [DecidableEq A] [DecidableEq τ]
    (a₀ : A) (R : A → Op ι) (a : A) :
    (pack e 0 R)ᴴ * (coordinates (outcome e a₀)).E a * pack e 0 R = (R a)ᴴ * R a := by
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [coordinates, Matrix.mul_diagonal, pack, Matrix.of_apply, outcome,
    Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Matrix.conjTranspose_apply,
    Matrix.zero_apply, star_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single a]
  · simp [Matrix.mul_apply]
  · intro b _ h
    simp [Ne.symm h]
  · simp

end Pack

/-- The space and isometric embedding are chosen before both the input
factor V and its refinement E. This also covers rank-deficient factors. -/
theorem dilation (A ι T : Type) [Fintype A] [Nonempty A] [Fintype ι] [DecidableEq ι]
    [Fintype T] [DecidableEq T] : Nonempty (Dilation A ι T) := by
  classical
  let n := Fintype.card (T ⊕ (A × ι))
  let e : Fin n ≃ T ⊕ (A × ι) := (Fintype.equivFin _).symm
  let W : Matrix (Fin n) T ℂ := pack e 1 (fun _ => 0)
  have hW : Wᴴ * W = 1 := by simp [W, pack_inner]
  refine ⟨⟨n, W, hW, ?_⟩⟩
  intro V E hpos hsum
  have factor (a : A) : ∃ B : Op ι, E a = Bᴴ * B :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hpos a)
  choose B hB using factor
  let Y := pack e 0 B
  have hWY : Wᴴ * Y = 0 := by simp [W, Y, pack_inner]
  have hYW : Yᴴ * W = 0 := by simp [W, Y, pack_inner]
  have hYY : Yᴴ * Y = Vᴴ * V := by
    simp only [Y, pack_inner, conjTranspose_zero, Matrix.zero_mul, zero_add, ← hB]
    exact hsum
  have hXX : (W * V)ᴴ * (W * V) = Vᴴ * V := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]
  have hXY : (W * V)ᴴ * Y = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, hWY, Matrix.mul_zero]
  have hYX : Yᴴ * (W * V) = 0 := by
    rw [← Matrix.mul_assoc, hYW, Matrix.zero_mul]
  have orth : (W * V - Y)ᴴ * (W * V + Y) = 0 := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hXX, hYY, hXY, hYX,
      add_zero, zero_add, sub_self]
  obtain ⟨U, hl, hr, hU⟩ := reflect _ _ orth
  let a₀ : A := Classical.arbitrary A
  let P := coordinates (outcome e a₀)
  refine ⟨changeBasis P U hl hr, fun a => ?_⟩
  rw [changeBasis_eval, hU]
  exact (pack_outcome e a₀ B a).trans (hB a).symm

#print axioms dilation
end MIPStar.Connes.Dinur.BridgePVM
