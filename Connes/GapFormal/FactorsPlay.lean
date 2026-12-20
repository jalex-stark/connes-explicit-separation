import Connes.GapFormal.FactorsTensor

/-! PRODUCT_CODE.md §2. Products of different commuting correlations. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Spatial SchmidtSlice Tsirelson Connes.Amplify
open scoped InnerProductSpace ComplexOrder

/-- The commuting strategy on the empty tuple of factors (PRODUCT_CODE.md §2). -/
def empty {P Q C D : Fin 0 → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (D i)] :
    CoStrategy (∀ i, P i) (∀ i, Q i) (∀ i, C i) (∀ i, D i) ℂ where
  ψ := 1
  norm_ψ := norm_one
  alice _ _ := 1
  bob _ _ := 1
  alice_pos _ _ := (ContinuousLinearMap.nonneg_iff_isPositive _).mp zero_le_one
  bob_pos _ _ := (ContinuousLinearMap.nonneg_iff_isPositive _).mp zero_le_one
  alice_sum _ := by simp
  bob_sum _ := by simp
  comm _ _ _ _ := rfl

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- Tensor products of arbitrary commuting witnesses realize the product law (PRODUCT_CODE.md
§2). -/
theorem product (p : ∀ i, Corr (X i) (Y i) (A i) (B i))
    (h : ∀ i, p i ∈ qc (X i) (Y i) (A i) (B i)) :
    corr p ∈ qc (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) := by
  induction n with
  | zero =>
    refine ⟨ℂ,inferInstance,inferInstance,inferInstance,empty,?_⟩
    funext x y a b
    simp [CoStrategy.corr,corr,empty,inner_self_eq_norm_sq_to_K]
  | succ n ih =>
    obtain ⟨H,_,_,_,S,hs⟩ := h 0
    obtain ⟨K,_,_,_,T,ht⟩ := ih (X:=fun i => X i.succ) (Y:=fun i => Y i.succ)
      (A:=fun i => A i.succ) (B:=fun i => B i.succ) (fun i => p i.succ) (fun i => h i.succ)
    refine ⟨Space H K,inferInstance,inferInstance,inferInstance,
      combine (P:=X) (Q:=Y) (C:=A) (D:=B) S T,?_⟩
    funext x y a b
    simp only [CoStrategy.corr,combine,pure_apply,pure_inner]
    rw [real_expect S,real_expect T,hs,ht,← Complex.ofReal_mul,Complex.ofReal_re]
    rw [corr,corr,Fin.prod_univ_succ]

#print axioms product
end MIPStar.GapFormal.Independent
