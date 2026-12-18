module

public import LeanMipstar.SchmidtSlice.Slice

@[expose] public section
/-!
# Expectations and the action on slices

This gives the algebra of the completed tensor product needed to
apply synchrony to arbitrary POVMs in `\label{eq:spatial}`.
-/

namespace MIPStar.SchmidtSlice

open UniformSpace Spatial ContinuousLinearMap
open scoped TensorProduct InnerProductSpace ComplexConjugate

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

open scoped ComplexOrder

variable (A C : E →L[ℂ] E) (B D : F →L[ℂ] F) (φ ψ : Space E F)

omit [CompleteSpace E] [CompleteSpace F] in
theorem pure_induction {p : Space E F → Prop} (hc : IsClosed {z | p z})
    (h0 : p 0) (ha : ∀ x y, p x → p y → p (x + y))
    (ht : ∀ x y, p (pureVec x y)) (z : Space E F) : p z := by
  induction z using Completion.induction_on with
  | hp => exact hc
  | ih v =>
    induction v using TensorProduct.induction_on with
    | zero => simpa only [Completion.coe_zero] using h0
    | tmul x y => exact ht x y
    | add x y hx hy => simpa only [Completion.coe_add] using ha _ _ hx hy

omit [CompleteSpace E] [CompleteSpace F] in
theorem pure_apply (x : E) (y : F) :
    tensorOp A B (pureVec x y) = pureVec (A x) (B y) := by
  rw [pureVec, tensorOp_coe, TensorProduct.map_tmul]
  rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem pure_inner (x u : E) (y v : F) :
    ⟪pureVec x y, pureVec u v⟫_ℂ = ⟪x, u⟫_ℂ * ⟪y, v⟫_ℂ := by
  rw [pureVec, pureVec, Completion.inner_coe, TensorProduct.inner_tmul]

omit [CompleteSpace E] [CompleteSpace F] in
theorem transfer (hA : A.IsPositive) (hB : B.IsPositive) :
    ⟪tensorOp A B φ, ψ⟫_ℂ = ⟪φ, tensorOp A B ψ⟫_ℂ := by
  induction φ using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha x y hx hy => rw [map_add, inner_add_left, inner_add_left, hx, hy]
  | ht x y =>
    induction ψ using pure_induction with
    | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h0 => simp
    | ha u v hu hv => rw [map_add, inner_add_right, inner_add_right, hu, hv]
    | ht u v =>
      rw [pure_apply, pure_apply, pure_inner, pure_inner,
        hA.inner_left_eq_inner_right, hB.inner_left_eq_inner_right]

omit [CompleteSpace E] [CompleteSpace F] in
theorem product_apply :
    tensorOp A B (tensorOp C D ψ) = tensorOp (A * C) (B * D) ψ := by
  induction ψ using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | ht x y =>
    rw [pure_apply, pure_apply, pure_apply]
    rfl

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_left : tensorOp (A + C) B ψ = tensorOp A B ψ + tensorOp C B ψ := by
  induction ψ using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | ht x y =>
    rw [pure_apply, pure_apply, pure_apply, add_apply]
    exact map_add (insertL (E := E) (B y)) _ _

omit [CompleteSpace E] [CompleteSpace F] in
theorem sum_right : tensorOp A (B + D) ψ = tensorOp A B ψ + tensorOp A D ψ := by
  induction ψ using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha x y hx hy => rw [map_add, map_add, map_add, hx, hy]; abel
  | ht x y =>
    rw [pure_apply, pure_apply, pure_apply, add_apply]
    exact map_add (insertR (F := F) (A x)) _ _

/-- A null event kills the state, also for nonprojective local effects. -/
theorem null_event (hA : A.IsPositive) (hB : B.IsPositive)
    (h : (⟪ψ, tensorOp A B ψ⟫_ℂ).re = 0) : tensorOp A B ψ = 0 := by
  have ha : (CFC.sqrt A).IsPositive :=
    nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hb : (CFC.sqrt B).IsPositive :=
    nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hh : tensorOp (CFC.sqrt A) (CFC.sqrt B)
      (tensorOp (CFC.sqrt A) (CFC.sqrt B) ψ) = tensorOp A B ψ := by
    rw [product_apply, CFC.sqrt_mul_sqrt_self A (nonneg_iff_isPositive.mpr hA),
      CFC.sqrt_mul_sqrt_self B (nonneg_iff_isPositive.mpr hB)]
  have hz : tensorOp (CFC.sqrt A) (CFC.sqrt B) ψ = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), transfer _ _ _ _ ha hb, hh]
    exact h
  rw [← hh, hz, map_zero]

omit [CompleteSpace F] in
theorem left_action (hA : A.IsPositive) (hB : B.IsPositive) (y : F) :
    left (tensorOp A B ψ) y = A (left ψ (B y)) := by
  apply ext_inner_left ℂ
  intro x
  rw [left_inner, ← transfer A B _ _ hA hB, pure_apply,
    ← hA.inner_left_eq_inner_right, left_inner]

omit [CompleteSpace E] in
theorem right_action (hA : A.IsPositive) (hB : B.IsPositive) (x : E) :
    right (tensorOp A B ψ) x = B (right ψ (A x)) := by
  apply ext_inner_left ℂ
  intro y
  rw [right_inner, ← transfer A B _ _ hA hB, pure_apply,
    ← hB.inner_left_eq_inner_right, right_inner]

end

end MIPStar.SchmidtSlice
