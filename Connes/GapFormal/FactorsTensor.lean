import Connes.GapFormal.FactorsGame

/-! PRODUCT_CODE.md §2. Tensor the head strategy with the strategy on the remaining factors. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Spatial SchmidtSlice Tsirelson Connes.Amplify
open scoped InnerProductSpace ComplexOrder
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable {P Q C D : Fin (n+1) → Type}
  [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]

omit [CompleteSpace H] [CompleteSpace K] in
/-- Tensoring the first measurement with the tail preserves normalization (PRODUCT_CODE.md §2). -/
lemma tuple_sum (p : C 0 → H →L[ℂ] H) (q : (∀ i : Fin n, C i.succ) → K →L[ℂ] K)
    (hp : ∑ a, p a = 1) (hq : ∑ b, q b = 1) :
    (∑ u : ∀ i, C i, tensorOp (p (u 0)) (q (fun i => u i.succ))) = 1 := by
  rw [← (Fin.consEquiv C).sum_comp
    (fun u => tensorOp (p (u 0)) (q (fun i => u i.succ))), Fintype.sum_prod_type]
  simpa [Fin.consEquiv] using tensor_sum p q hp hq

/-- Completed Hilbert tensor product with no assumption on the dimension of either space
(PRODUCT_CODE.md §2). -/
def combine (S : CoStrategy (P 0) (Q 0) (C 0) (D 0) H)
    (T : CoStrategy (∀ i : Fin n, P i.succ) (∀ i : Fin n, Q i.succ)
      (∀ i : Fin n, C i.succ) (∀ i : Fin n, D i.succ) K) :
    CoStrategy (∀ i, P i) (∀ i, Q i) (∀ i, C i) (∀ i, D i) (Space H K) where
  ψ := pureVec S.ψ T.ψ
  norm_ψ := by rw [norm_pure,S.norm_ψ,T.norm_ψ,one_mul]
  alice x a := tensorOp (S.alice (x 0) (a 0)) (T.alice (fun i => x i.succ) (fun i => a i.succ))
  bob y b := tensorOp (S.bob (y 0) (b 0)) (T.bob (fun i => y i.succ) (fun i => b i.succ))
  alice_pos _ _ := tensor_pos (S.alice_pos _ _) (T.alice_pos _ _)
  bob_pos _ _ := tensor_pos (S.bob_pos _ _) (T.bob_pos _ _)
  alice_sum _ := tuple_sum (C:=C) _ _ (S.alice_sum _) (T.alice_sum _)
  bob_sum _ := tuple_sum (C:=D) _ _ (S.bob_sum _) (T.bob_sum _)
  comm _ _ _ _ := tensor_comm (S.comm _ _ _ _) (T.comm _ _ _ _)

#print axioms tuple_sum
#print axioms combine
end MIPStar.GapFormal.Independent
