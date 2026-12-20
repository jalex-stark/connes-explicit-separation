import LeanMipstar.Game.Basic

/-!
# Parallel repetition of a nonlocal game

Bavarian–Vidick–Yuen, "Anchored parallel repetition for nonlocal games",
Definition "Parallel repetition of a nonlocal game"
(line 500).

* `Game.pow G n`: the `n`-fold repetition `Gⁿ`, with questions `Fin n → X`, `Fin n → Y`,
  answers `Fin n → A`, `Fin n → B`, product weights and the product predicate.
* `Game.total_pow`, `Game.μ_pow`: the total weight and the question distribution of `Gⁿ` are
  products.
* `Game.winProb_pow_prodCorr`: the winning probability of a product correlation is the `n`-th
  power.
* `QStrategy.pow`: the `n`-fold tensor power of a strategy; `QStrategy.corr_pow`.
* `Game.qValue_pow_le`, `Game.cValue_pow_le`: `ω*(G)ⁿ ≤ ω*(Gⁿ)` and `ω(G)ⁿ ≤ ω(Gⁿ)`.
-/

open scoped Kronecker ComplexOrder
open Matrix Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

namespace MIPStar

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace Game

/-- The `n`-fold parallel repetition `Gⁿ` (BVY, Definition at line 500): the weight of
`(𝐱, 𝐲)` is `∏ᵢ w(𝐱ᵢ, 𝐲ᵢ)` (so `μⁿ = μ × ⋯ × μ`, see `Game.μ_pow`) and the predicate is
`Vⁿ(𝐱, 𝐲, 𝐚, 𝐛) = ∏ᵢ V(𝐱ᵢ, 𝐲ᵢ, 𝐚ᵢ, 𝐛ᵢ)`. -/
def pow (G : Game X Y A B) (n : ℕ) : Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) where
  w x y := ∏ i, G.w (x i) (y i)
  w_nonneg _ _ := Finset.prod_nonneg fun i _ => G.w_nonneg _ _
  V x y a b := decide (∀ i, G.V (x i) (y i) (a i) (b i) = true)

/-- Collapsing a double sum over tuples of a product into a product of double sums. -/
theorem sum_sum_prod_pi {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (f : Fin n → α → β → ℝ) :
    ∑ x : Fin n → α, ∑ y : Fin n → β, ∏ i, f i (x i) (y i) = ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]

/-- The total weight of `Gⁿ` is the `n`-th power of the total weight of `G`. -/
theorem total_pow (G : Game X Y A B) (n : ℕ) : (G.pow n).total = G.total ^ n := by
  simp only [total, pow]
  rw [sum_sum_prod_pi (fun _ x y => G.w x y), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The question distribution of `Gⁿ` is the product distribution `μⁿ`. -/
theorem μ_pow (G : Game X Y A B) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) :
    (G.pow n).μ x y = ∏ i, G.μ (x i) (y i) := by
  simp only [μ, total_pow]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The product correlation `p⊗ⁿ`: `p⊗ⁿ(𝐱, 𝐲, 𝐚, 𝐛) = ∏ᵢ p(𝐱ᵢ, 𝐲ᵢ, 𝐚ᵢ, 𝐛ᵢ)`. -/
def prodCorr (p : Corr X Y A B) (n : ℕ) : Corr (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  fun x y a b => ∏ i, p (x i) (y i) (a i) (b i)

/-- The product of indicators is the indicator of the conjunction. -/
theorem ite_forall_prod {n : ℕ} (P : Fin n → Bool) (q : Fin n → ℝ) :
    (if decide (∀ i, P i = true) then ∏ i, q i else 0) = ∏ i, if P i then q i else 0 := by
  by_cases h : ∀ i, P i = true
  · rw [if_pos (decide_eq_true h)]
    exact Finset.prod_congr rfl fun i _ => by simp [h i]
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have h' : ¬ ∀ i, P i = true := fun h' => hi (h' i)
    simp only [h', decide_false]
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp [hi]

/-- The winning probability of a product correlation in `Gⁿ` is the `n`-th power of the winning
probability in `G`. -/
theorem winProb_pow_prodCorr (G : Game X Y A B) (p : Corr X Y A B) (n : ℕ) :
    (G.pow n).winProb (prodCorr p n) = G.winProb p ^ n := by
  have h : ∀ (x : Fin n → X) (y : Fin n → Y),
      (G.pow n).μ x y * (∑ a, ∑ b, if (G.pow n).V x y a b then prodCorr p n x y a b else 0)
        = ∏ i, (G.μ (x i) (y i) *
            ∑ a, ∑ b, if G.V (x i) (y i) a b then p (x i) (y i) a b else 0) := by
    intro x y
    rw [Finset.prod_mul_distrib, μ_pow]
    congr 1
    simp only [pow, prodCorr]
    simp_rw [ite_forall_prod]
    exact sum_sum_prod_pi (fun i a b => if G.V (x i) (y i) a b then p (x i) (y i) a b else 0)
  simp only [winProb]
  simp_rw [h]
  rw [sum_sum_prod_pi (fun _ x y => G.μ x y *
    ∑ a, ∑ b, if G.V x y a b then p x y a b else 0), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The deterministic correlation of coordinatewise strategies is the product correlation. -/
theorem detCorr_pow (f : X → A) (g : Y → B) (n : ℕ) :
    detCorr (fun (x : Fin n → X) i => f (x i)) (fun (y : Fin n → Y) i => g (y i)) =
      prodCorr (detCorr f g) n := by
  classical
  funext x y a b
  simp only [detCorr, prodCorr]
  by_cases h : ∀ i, f (x i) = a i ∧ g (y i) = b i
  · have h1 : (fun i => f (x i)) = a := funext fun i => (h i).1
    have h2 : (fun i => g (y i)) = b := funext fun i => (h i).2
    rw [if_pos ⟨h1, h2⟩]
    exact (Finset.prod_eq_one fun i _ => if_pos (h i)).symm
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [if_neg, Finset.prod_eq_zero (Finset.mem_univ i)]
    · rw [if_neg]; exact fun h' => hi h'.1 h'.2
    · rintro ⟨h1, h2⟩
      exact hi (congrFun h1 i) (congrFun h2 i)

end Game

/-! ### Tensor powers of matrices, vectors and strategies -/

/-- The `n`-fold tensor product `M₀ ⊗ ⋯ ⊗ M_{n-1}` of square matrices, indexed by tuples. -/
def piKron {ι : Type*} {n : ℕ} (M : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  fun α β => ∏ i, M i (α i) (β i)

section piKron

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem piKron_mul (M N : Fin n → Matrix ι ι ℂ) :
    piKron M * piKron N = piKron fun i => M i * N i := by
  ext α β
  simp only [piKron, mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.prod_mul_distrib]

theorem piKron_conjTranspose (M : Fin n → Matrix ι ι ℂ) :
    (piKron M)ᴴ = piKron fun i => (M i)ᴴ := by
  ext α β
  simp [piKron, conjTranspose_apply]

theorem piKron_one [DecidableEq ι] : piKron (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext α β
  simp only [piKron, one_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]
    have : ∃ i, α i ≠ β i := by
      by_contra h'; push_neg at h'; exact h (funext h')
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem sum_piKron {α : Type*} [Fintype α] (E : α → Matrix ι ι ℂ) :
    ∑ a : Fin n → α, piKron (fun i => E (a i)) = piKron fun _ => ∑ a, E a := by
  ext β γ
  simp only [piKron, Matrix.sum_apply]
  rw [Fintype.prod_sum]

set_option linter.deprecated false in
theorem piKron_posSemidef {M : Fin n → Matrix ι ι ℂ} (hM : ∀ i, (M i).PosSemidef) :
    (piKron M).PosSemidef := by
  choose F hF using fun i => posSemidef_iff_eq_conjTranspose_mul_self.mp (hM i)
  have : piKron M = (piKron F)ᴴ * piKron F := by
    rw [piKron_conjTranspose, piKron_mul]
    exact congrArg piKron (funext hF)
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

end piKron

/-- The `n`-th tensor power of a POVM, applied coordinatewise to a tuple of questions: the POVM
`𝐚 ↦ ⊗ᵢ E_{𝐱ᵢ}(𝐚ᵢ)` on `(ℂ^ι)^{⊗n}`. -/
def POVM.piPow {Q : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (P : Q → POVM A ι)
    (x : Fin n → Q) : POVM (Fin n → A) (Fin n → ι) where
  E a := piKron fun i => (P (x i)).E (a i)
  posSemidef a := piKron_posSemidef fun i => (P (x i)).posSemidef (a i)
  sum_eq_one := by
    ext β γ
    simp only [piKron, Matrix.sum_apply]
    rw [← Fintype.prod_sum (fun i a => (P (x i)).E a (β i) (γ i))]
    have h1 : ∀ i, ∑ a, (P (x i)).E a (β i) (γ i) = (1 : Matrix ι ι ℂ) (β i) (γ i) := by
      intro i; rw [← Matrix.sum_apply, (P (x i)).sum_eq_one]
    simp_rw [h1]
    exact congrFun (congrFun (piKron_one (ι := ι) (n := n)) β) γ

section StrategyPow

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The equivalence `ιAⁿ × ιBⁿ ≃ (ιA × ιB)ⁿ`. -/
def pairPiEquiv (ιA ιB : Type*) (n : ℕ) : (Fin n → ιA) × (Fin n → ιB) ≃ (Fin n → ιA × ιB) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ιA) (fun _ => ιB)).symm

/-- The tensor power `ψ^{⊗n}` of a bipartite vector, as a bipartite vector on `ιAⁿ × ιBⁿ`. -/
def vecPow {n : ℕ} (ψ : ιA × ιB → ℂ) : (Fin n → ιA) × (Fin n → ιB) → ℂ :=
  fun p => ∏ i, ψ (p.1 i, p.2 i)

/-- The key identity: expectations factor over tensor powers. -/
theorem star_vecPow_kron {n : ℕ} (ψ : ιA × ιB → ℂ) (M : Fin n → Matrix ιA ιA ℂ)
    (N : Fin n → Matrix ιB ιB ℂ) :
    star (vecPow (n := n) ψ) ⬝ᵥ ((piKron M ⊗ₖ piKron N) *ᵥ vecPow ψ) =
      ∏ i, star ψ ⬝ᵥ ((M i ⊗ₖ N i) *ᵥ ψ) := by
  simp only [dotProduct, mulVec, kroneckerMap_apply, Pi.star_apply, vecPow, piKron]
  simp_rw [Finset.mul_sum]
  rw [Fintype.prod_sum]
  rw [← (pairPiEquiv ιA ιB n).symm.sum_comp]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.prod_sum]
  rw [← (pairPiEquiv ιA ιB n).symm.sum_comp]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp only [pairPiEquiv, Equiv.symm_symm, Equiv.arrowProdEquivProdArrow_apply, star_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- The `n`-fold tensor power of a strategy for `G`, a strategy for `Gⁿ` on `ιAⁿ ⊗ ιBⁿ`. -/
def QStrategy.pow (S : QStrategy X Y A B ιA ιB) (n : ℕ) :
    QStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) (Fin n → ιA) (Fin n → ιB) where
  ψ := vecPow S.ψ
  norm_ψ := by
    have h := star_vecPow_kron (n := n) S.ψ (fun _ => 1) (fun _ => 1)
    simp only [piKron_one, one_kronecker_one, one_mulVec, S.norm_ψ, Finset.prod_const_one] at h
    exact h
  alice x := POVM.piPow S.alice x
  bob y := POVM.piPow S.bob y

/-- The expectation of a positive semidefinite matrix is real. -/
theorem ofReal_re_expect {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (v : ι → ℂ) : ((star v ⬝ᵥ (M *ᵥ v)).re : ℂ) = star v ⬝ᵥ (M *ᵥ v) := by
  have h := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
  apply Complex.ext <;> simp [h.2]

/-- The correlation of the tensor-power strategy is the product correlation. -/
theorem QStrategy.corr_pow (S : QStrategy X Y A B ιA ιB) (n : ℕ) :
    (S.pow n).corr = Game.prodCorr S.corr n := by
  funext x y a b
  simp only [QStrategy.corr, QStrategy.pow, POVM.piPow, Game.prodCorr]
  rw [star_vecPow_kron]
  have h : ∀ i, star S.ψ ⬝ᵥ (((S.alice (x i)).E (a i) ⊗ₖ (S.bob (y i)).E (b i)) *ᵥ S.ψ) =
      ((star S.ψ ⬝ᵥ (((S.alice (x i)).E (a i) ⊗ₖ (S.bob (y i)).E (b i)) *ᵥ S.ψ)).re : ℂ) :=
    fun i => (ofReal_re_expect
      (((S.alice (x i)).posSemidef (a i)).kronecker ((S.bob (y i)).posSemidef (b i))) _).symm
  rw [Finset.prod_congr rfl fun i _ => h i, ← Complex.ofReal_prod, Complex.ofReal_re]

end StrategyPow

/-! ### Values of the repeated game -/

namespace Game

/-- A continuity step: if every `c ∈ [0, q)` has `cⁿ ≤ Q` then `qⁿ ≤ Q`. -/
theorem pow_le_of_forall_lt {q Q : ℝ} (hq : 0 < q) (n : ℕ)
    (h : ∀ c, 0 ≤ c → c < q → c ^ n ≤ Q) : q ^ n ≤ Q := by
  have ht : Tendsto (fun c : ℝ => c ^ n) (𝓝[<] q) (𝓝 (q ^ n)) :=
    ((continuous_pow n).tendsto q).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hq] with c hc
  exact h c hc.1.le hc.2

/-- `G⁰` is won with probability one by every correlation. -/
theorem winProb_pow_zero (G : Game X Y A B) {p : Corr (Fin 0 → X) (Fin 0 → Y) (Fin 0 → A)
    (Fin 0 → B)} (hp : p.IsProb) : (G.pow 0).winProb p = 1 := by
  have hμ : ∀ x y, (G.pow 0).μ x y = 1 := fun x y => by
    rw [μ_pow]; exact Finset.prod_of_isEmpty _
  have hV : ∀ x y a b, (G.pow 0).V x y a b = true := fun x y a b => by
    simp only [pow]; exact decide_eq_true fun (i : Fin 0) => i.elim0
  simp only [winProb, hμ, hV, if_true, one_mul, hp.sum_eq_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_unique, one_smul]

/-- The quantum value of `Gⁿ` is at least `ω*(G)ⁿ` (play a product strategy). -/
theorem qValue_pow_le (G : Game X Y A B) (n : ℕ) : G.qValue ^ n ≤ (G.pow n).qValue := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    have S := QStrategy.ofDet (X := Fin 0 → X) (Y := Fin 0 → Y) (A := Fin 0 → A)
      (B := Fin 0 → B) (fun _ i => i.elim0) (fun _ i => i.elim0)
    have := (G.pow 0).le_qValue S
    rwa [winProb_pow_zero _ S.corr_isProb] at this
  rcases (G.qValue_nonneg).lt_or_eq with hq | hq
  · refine pow_le_of_forall_lt hq n fun c hc hcq => ?_
    obtain ⟨ιA, ιB, _, _, _, _, S, hS⟩ := G.exists_qStrategy_gt hc hcq
    calc c ^ n ≤ G.winProb S.corr ^ n := pow_le_pow_left₀ hc hS.le n
      _ = (G.pow n).winProb (S.pow n).corr := by
          rw [QStrategy.corr_pow, winProb_pow_prodCorr]
      _ ≤ _ := (G.pow n).le_qValue _
  · rw [← hq, zero_pow hn.ne']
    exact (G.pow n).qValue_nonneg

/-- The classical value of `Gⁿ` is at least `ω(G)ⁿ`. -/
theorem cValue_pow_le (G : Game X Y A B) (n : ℕ) : G.cValue ^ n ≤ (G.pow n).cValue := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero]
    have := (G.pow 0).le_cValue (fun (_ : Fin 0 → X) i => i.elim0)
      (fun (_ : Fin 0 → Y) i => (i.elim0 : B))
    rwa [winProb_pow_zero _ (detCorr_isProb _ _)] at this
  rcases (G.cValue_nonneg).lt_or_eq with hq | hq
  · refine pow_le_of_forall_lt hq n fun c hc hcq => ?_
    have hne : {v | ∃ (f : X → A) (g : Y → B), G.winProb (detCorr f g) = v}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h' := hcq
      rw [cValue, hne, Real.sSup_empty] at h'
      exact absurd hc (not_le.mpr h')
    obtain ⟨_, ⟨f, g, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hcq
    calc c ^ n ≤ G.winProb (detCorr f g) ^ n := pow_le_pow_left₀ hc hlt.le n
      _ = (G.pow n).winProb (detCorr (fun (x : Fin n → X) i => f (x i))
            (fun (y : Fin n → Y) i => g (y i))) := by
          rw [detCorr_pow, winProb_pow_prodCorr]
      _ ≤ _ := (G.pow n).le_cValue _ _
  · rw [← hq, zero_pow hn.ne']
    exact (G.pow n).cValue_nonneg

end Game

end MIPStar
