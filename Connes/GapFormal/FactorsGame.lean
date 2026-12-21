import Connes.GapFormal.Games

/-! PRODUCT_CODE.md §2. Independent coordinates with distinct finite alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Fin n → Type}

section

/-- Product weights and all-win predicate as in Game.pow, allowing different factors
(PRODUCT_CODE.md §2). -/
def game (G : ∀ i, Game (X i) (Y i) (A i) (B i)) :
    Game (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) where
  w x y := ∏ i, (G i).w (x i) (y i)
  w_nonneg _ _ := prod_nonneg fun i _ => (G i).w_nonneg _ _
  V x y a b := decide (∀ i, (G i).V (x i) (y i) (a i) (b i) = true)

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Factor a double sum of coordinate products over dependent tuples (PRODUCT_CODE.md §2). -/
lemma sum_pi (f : ∀ i, X i → Y i → ℝ) :
    ∑ x : ∀ i, X i, ∑ y : ∀ i, Y i, ∏ i, f i (x i) (y i) = ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]

variable (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- The total weight is the product of the individual weights (PRODUCT_CODE.md §2). -/
lemma total : (game G).total = ∏ i, (G i).total :=
  sum_pi (fun i => (G i).w)

/-- The normalized question law factors coordinate by coordinate (PRODUCT_CODE.md §2). -/
lemma law (x : ∀ i, X i) (y : ∀ i, Y i) :
    (game G).μ x y = ∏ i, (G i).μ (x i) (y i) := by
  simp only [Game.μ,total,prod_div_distrib]
  rfl

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- Product of the correlations on the individual alphabets (PRODUCT_CODE.md §2). -/
def corr (p : ∀ i, Corr (X i) (Y i) (A i) (B i)) :
    Corr (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) :=
  fun x y a b => ∏ i, p i (x i) (y i) (a i) (b i)

/-- The success of a product correlation is the product of its successes (PRODUCT_CODE.md §2). -/
lemma chance (p : ∀ i, Corr (X i) (Y i) (A i) (B i)) :
    (game G).winProb (corr p) = ∏ i, (G i).winProb (p i) := by
  unfold Game.winProb
  rw [← sum_pi]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, law]
  congr 1
  simp only [game,corr,Game.ite_forall_prod]
  exact sum_pi (fun i a b => if (G i).V (x i) (y i) a b then p i (x i) (y i) a b else 0)

end

section
open Spatial SchmidtSlice Tsirelson Connes.Amplify
open scoped InnerProductSpace ComplexOrder

/-! PRODUCT_CODE.md §2. Tensor the head strategy with the strategy on the remaining factors. -/
section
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

end

/-! PRODUCT_CODE.md §2. Products of different commuting correlations. -/
section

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

end

end

/-! PRODUCT_CODE.md §2. Commuting value for independent, unlike factors. -/
section
open Tsirelson

variable (G : ∀ i, Game (X i) (Y i) (A i) (B i))
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- Perfect commuting value is preserved without any finite-dimensional witness (PRODUCT_CODE.md
§2). -/
theorem perfect (h : ∀ i, (G i).coValue = 1) : (game G).coValue = 1 := by
  have w (i : Fin n) : ∃ p ∈ qc (X i) (Y i) (A i) (B i), (G i).winProb p = 1 := by
    obtain ⟨H,_,_,_,S,k⟩ := (G i).coValue_attained
    exact ⟨S.corr,⟨H,inferInstance,inferInstance,inferInstance,S,rfl⟩,k.trans (h i)⟩
  choose p k e using w
  obtain ⟨H,_,_,_,S,r⟩ := product p k
  apply le_antisymm (game G).coValue_le_one
  have t := (game G).le_coValue S
  simpa only [r,chance,e,prod_const_one] using t

end

end MIPStar.GapFormal.Independent
