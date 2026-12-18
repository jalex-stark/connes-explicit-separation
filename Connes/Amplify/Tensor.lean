module

public import LeanMipstar.SchmidtSlice.Actions
public import LeanMipstar.Game.Basic

@[expose] public section
/-! Positive measurements on tensor products of arbitrary Hilbert spaces.
The completed tensor product is the one in LeanMipstar/Spatial/Tensor.
SchmidtSlice/Actions supplies the action and density formulas. -/
namespace MIPStar.Connes.Amplify

open Spatial SchmidtSlice ContinuousLinearMap
open scoped InnerProductSpace TensorProduct ComplexOrder
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable {a c : H →L[ℂ] H} {b d : K →L[ℂ] K}

theorem tensor_comm (hac : a*c = c*a) (hbd : b*d = d*b) :
    tensorOp a b * tensorOp c d = tensorOp c d * tensorOp a b := by
  ext z
  rw [mul_apply_eq_comp,mul_apply_eq_comp,product_apply,product_apply,hac,hbd]

theorem tensor_sum {I J : Type} [Fintype I] [Fintype J]
    (p : I → H →L[ℂ] H) (q : J → K →L[ℂ] K) (hp : ∑ i, p i = 1)
    (hq : ∑ j, q j = 1) :
    (∑ i, ∑ j, tensorOp (p i) (q j)) = 1 := by
  ext z
  induction z using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha u v hu hv => rw [map_add,map_add,hu,hv]
  | ht x y =>
    have hx : ∑ i, p i x = x := by rw [← _root_.sum_apply,hp]; rfl
    have hy : ∑ j, q j y = y := by rw [← _root_.sum_apply,hq]; rfl
    simp only [_root_.sum_apply,pure_apply,one_apply_eq_self]
    have v (i : I) : ∑ j, pureVec (p i x) (q j y) = pureVec (p i x) y :=
      (map_sum (insertR (p i x)) (fun j => q j y) Finset.univ).symm.trans
        (congrArg (insertR (p i x)) hy)
    simp_rw [v]
    exact (map_sum (insertL y) (fun i => p i x) Finset.univ).symm.trans
      (congrArg (insertL y) hx)

theorem tensor_tuple_sum {A : Type} [Fintype A] {n : ℕ}
    (p : A → H →L[ℂ] H) (q : (Fin n → A) → K →L[ℂ] K)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    (∑ u : Fin (n+1) → A, tensorOp (p (u 0)) (q (fun i => u i.succ))) = 1 := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp
    (fun u => tensorOp (p (u 0)) (q (fun i => u i.succ))), Fintype.sum_prod_type]
  simpa [Fin.consEquiv] using tensor_sum p q hp hq

variable [CompleteSpace H] [CompleteSpace K]

theorem tensor_pos (ha : a.IsPositive) (hb : b.IsPositive) : (tensorOp a b).IsPositive := by
  refine ⟨fun u v => transfer _ _ u v ha hb,fun z => ?_⟩
  have ha' : (CFC.sqrt a).IsPositive :=
    nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have hb' : (CFC.sqrt b).IsPositive :=
    nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  have t := transfer _ _ (tensorOp (CFC.sqrt a) (CFC.sqrt b) z) z ha' hb'
  rw [product_apply,CFC.sqrt_mul_sqrt_self a (nonneg_iff_isPositive.mpr ha),
    CFC.sqrt_mul_sqrt_self b (nonneg_iff_isPositive.mpr hb)] at t
  rw [reApplyInnerSelf_apply,t]
  exact inner_self_nonneg

#print axioms tensor_tuple_sum
#print axioms tensor_pos
end
end MIPStar.Connes.Amplify
