module

public import LeanMipstar.Game.Defs

@[expose] public section
/-!
# Basic API for games and values

Correlations of strategies are probability distributions, winning probabilities lie in `[0, 1]`,
the three values are suprema that can be bounded strategy by strategy, and
`0 ≤ ω ≤ ω* ≤ ω^co ≤ 1`.
-/

open scoped Kronecker ComplexOrder InnerProductSpace
open Matrix

namespace MIPStar

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A correlation is a probability distribution over answers for every question pair. -/
structure Corr.IsProb (p : Corr X Y A B) : Prop where
  nonneg : ∀ x y a b, 0 ≤ p x y a b
  sum_eq_one : ∀ x y, ∑ a, ∑ b, p x y a b = 1

/-! ### Helper lemmas on matrices -/

/-- Kronecker products distribute over double sums. -/
theorem sum_kronecker_sum {α β ι κ : Type*} [Fintype α] [Fintype β] (E : α → Matrix ι ι ℂ)
    (F : β → Matrix κ κ ℂ) : ∑ a, ∑ b, E a ⊗ₖ F b = (∑ a, E a) ⊗ₖ (∑ b, F b) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]

/-- The expectation of a positive semidefinite matrix has nonnegative real part. -/
theorem re_star_dotProduct_mulVec_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1

/-- Expectations are invariant under simultaneous reindexing of the matrix and the vector. -/
theorem star_dotProduct_submatrix_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n n ℂ) (e : n ≃ m) (v : n → ℂ) :
    star (v ∘ e.symm) ⬝ᵥ (M.submatrix e.symm e.symm *ᵥ (v ∘ e.symm)) =
      star v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply, Pi.star_apply]
  rw [← e.symm.sum_comp (fun i => star (v i) * ∑ j, M i j * v j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.symm.sum_comp (fun j => M (e.symm i) j * v j)]

theorem Game.detCorr_isProb (f : X → A) (g : Y → B) : (Game.detCorr f g).IsProb := by
  classical
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · unfold Game.detCorr; split_ifs <;> norm_num
  · unfold Game.detCorr
    convert (Finset.sum_ite_eq' Finset.univ (f x) fun _ => (1 : ℝ)) using 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : f x = a
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · simp

theorem QStrategy.corr_isProb {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) : S.corr.IsProb := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · exact re_star_dotProduct_mulVec_nonneg
      (((S.alice x).posSemidef a).kronecker ((S.bob y).posSemidef b)) _
  · have h : ∑ a, ∑ b, star S.ψ ⬝ᵥ (((S.alice x).E a ⊗ₖ (S.bob y).E b) *ᵥ S.ψ) = 1 := by
      simp_rw [← dotProduct_sum, ← sum_mulVec, sum_kronecker_sum, (S.alice x).sum_eq_one,
        (S.bob y).sum_eq_one, one_kronecker_one, one_mulVec, S.norm_ψ]
    simp only [QStrategy.corr, ← Complex.re_sum, h, Complex.one_re]

theorem CoStrategy.corr_isProb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy X Y A B H) : S.corr.IsProb := by
  refine ⟨fun x y a b => ?_, fun x y => ?_⟩
  · have ha := S.alice_pos x a
    have hb := S.bob_pos y b
    rw [← ContinuousLinearMap.nonneg_iff_isPositive] at ha hb
    have hab := Commute.mul_nonneg ha hb (S.comm x y a b)
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at hab
    exact hab.re_inner_nonneg_right S.ψ
  · have h : ∑ a, ∑ b, ⟪S.ψ, S.alice x a (S.bob y b S.ψ)⟫_ℂ = 1 := by
      have hB : ∑ b, S.bob y b S.ψ = S.ψ := by
        rw [← _root_.sum_apply, S.bob_sum]; rfl
      have hA : ∑ a, S.alice x a S.ψ = S.ψ := by
        rw [← _root_.sum_apply, S.alice_sum]; rfl
      calc ∑ a, ∑ b, ⟪S.ψ, S.alice x a (S.bob y b S.ψ)⟫_ℂ
          = ⟪S.ψ, ∑ a, S.alice x a (∑ b, S.bob y b S.ψ)⟫_ℂ := by simp [map_sum]
        _ = 1 := by
          rw [hB, hA, inner_self_eq_norm_sq_to_K, S.norm_ψ]; simp
    simp only [CoStrategy.corr, ← Complex.re_sum, h, Complex.one_re]

/-! ### Reindexing strategies -/

/-- Transport a POVM along an equivalence of index types. -/
def POVM.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : POVM A ι) (e : ι ≃ κ) : POVM A κ where
  E a := (P.E a).submatrix e.symm e.symm
  posSemidef a := (P.posSemidef a).submatrix _
  sum_eq_one := by
    have h : ∑ a, (P.E a).submatrix e.symm e.symm = (∑ a, P.E a).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.sum_apply]
    rw [h, P.sum_eq_one, submatrix_one_equiv]

/-- Transport a tensor-product strategy along equivalences of the local index types. -/
def QStrategy.reindex {ιA ιB κA κB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (S : QStrategy X Y A B ιA ιB) (eA : ιA ≃ κA) (eB : ιB ≃ κB) :
    QStrategy X Y A B κA κB where
  ψ := S.ψ ∘ (eA.prodCongr eB).symm
  norm_ψ := by
    have := star_dotProduct_submatrix_mulVec (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ)
      (eA.prodCongr eB) S.ψ
    rwa [submatrix_one_equiv, one_mulVec, one_mulVec, S.norm_ψ] at this
  alice x := (S.alice x).reindex eA
  bob y := (S.bob y).reindex eB

/-- Reindexing does not change the correlation. -/
@[simp]
theorem QStrategy.corr_reindex {ιA ιB κA κB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB]
    [DecidableEq ιB] [Fintype κA] [DecidableEq κA] [Fintype κB] [DecidableEq κB]
    (S : QStrategy X Y A B ιA ιB) (eA : ιA ≃ κA) (eB : ιB ≃ κB) :
    (S.reindex eA eB).corr = S.corr := by
  funext x y a b
  simp only [QStrategy.corr, QStrategy.reindex, POVM.reindex]
  have h : ((S.alice x).E a).submatrix eA.symm eA.symm ⊗ₖ
      ((S.bob y).E b).submatrix eB.symm eB.symm
      = ((S.alice x).E a ⊗ₖ (S.bob y).E b).submatrix (eA.prodCongr eB).symm
        (eA.prodCongr eB).symm := by
    ext ⟨i, k⟩ ⟨j, l⟩; rfl
  rw [h, star_dotProduct_submatrix_mulVec]

namespace Game

variable (G : Game X Y A B)

theorem total_nonneg : 0 ≤ G.total :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => G.w_nonneg x y

theorem μ_nonneg (x : X) (y : Y) : 0 ≤ G.μ x y :=
  div_nonneg (G.w_nonneg x y) G.total_nonneg

theorem sum_μ (h : G.total ≠ 0) : ∑ x, ∑ y, G.μ x y = 1 := by
  simp only [μ, ← Finset.sum_div]
  exact div_self h

theorem sum_μ_le_one : ∑ x, ∑ y, G.μ x y ≤ 1 := by
  by_cases h : G.total = 0
  · simp [μ, h]
  · exact (G.sum_μ h).le

/-- The winning part of a probability distribution over answers lies in `[0, 1]`. -/
theorem winSum_mem {p : Corr X Y A B} (hp : p.IsProb) (x : X) (y : Y) :
    0 ≤ (∑ a, ∑ b, if G.V x y a b then p x y a b else 0) ∧
      (∑ a, ∑ b, if G.V x y a b then p x y a b else 0) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact hp.nonneg x y a b
      · exact le_rfl
  · calc (∑ a, ∑ b, if G.V x y a b then p x y a b else 0) ≤ ∑ a, ∑ b, p x y a b := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact le_rfl
          · exact hp.nonneg x y a b
      _ = 1 := hp.sum_eq_one x y

theorem winProb_nonneg {p : Corr X Y A B} (hp : p.IsProb) : 0 ≤ G.winProb p := by
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (G.μ_nonneg x y) (G.winSum_mem hp x y).1

theorem winProb_le_one {p : Corr X Y A B} (hp : p.IsProb) : G.winProb p ≤ 1 := by
  calc G.winProb p ≤ ∑ x, ∑ y, G.μ x y * 1 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (G.winSum_mem hp x y).2 (G.μ_nonneg x y)
    _ ≤ 1 := by simpa using G.sum_μ_le_one

theorem winProb_detCorr (f : X → A) (g : Y → B) :
    G.winProb (detCorr f g) = ∑ x, ∑ y, G.μ x y * if G.V x y (f x) (g y) then 1 else 0 := by
  classical
  unfold winProb detCorr
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Finset.sum_eq_single (f x), Finset.sum_eq_single (g y)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · simp

/-! ### The classical value -/

theorem le_cValue (f : X → A) (g : Y → B) : G.winProb (detCorr f g) ≤ G.cValue := by
  refine le_csSup ⟨1, ?_⟩ ⟨f, g, rfl⟩
  rintro _ ⟨f', g', rfl⟩
  exact G.winProb_le_one (detCorr_isProb f' g')

theorem cValue_le {c : ℝ} (hc : 0 ≤ c) (h : ∀ (f : X → A) (g : Y → B),
    G.winProb (detCorr f g) ≤ c) : G.cValue ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨f, g, rfl⟩
  exact h f g

theorem cValue_nonneg : 0 ≤ G.cValue := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨f, g, rfl⟩
  exact G.winProb_nonneg (detCorr_isProb f g)

theorem cValue_le_one : G.cValue ≤ 1 := by
  exact G.cValue_le zero_le_one fun f g => G.winProb_le_one (detCorr_isProb f g)

/-! ### The entangled value -/

theorem le_qValue {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : QStrategy X Y A B ιA ιB) : G.winProb S.corr ≤ G.qValue := by
  refine le_csSup ⟨1, ?_⟩ ⟨Fin (Fintype.card ιA), Fin (Fintype.card ιB), inferInstance,
    inferInstance, inferInstance, inferInstance,
    S.reindex (Fintype.equivFin ιA) (Fintype.equivFin ιB), by rw [QStrategy.corr_reindex]⟩
  rintro _ ⟨_, _, _, _, _, _, S', rfl⟩
  exact G.winProb_le_one S'.corr_isProb

theorem qValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (ιA ιB : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
      (S : QStrategy X Y A B ιA ιB), G.winProb S.corr ≤ c) : G.qValue ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨ιA, ιB, _, _, _, _, S, rfl⟩
  exact h ιA ιB S

theorem exists_qStrategy_gt {c : ℝ} (hc : 0 ≤ c) (h : c < G.qValue) :
    ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB) (_ : DecidableEq ιB)
      (S : QStrategy X Y A B ιA ιB), c < G.winProb S.corr := by
  have hne : {v | ∃ (ιA ιB : Type) (_ : Fintype ιA) (_ : DecidableEq ιA) (_ : Fintype ιB)
      (_ : DecidableEq ιB) (S : QStrategy X Y A B ιA ιB), G.winProb S.corr = v}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h' := h
    rw [qValue, hne, Real.sSup_empty] at h'
    exact absurd hc (not_le.mpr h')
  obtain ⟨_, ⟨ιA, ιB, i1, i2, i3, i4, S, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
  exact ⟨ιA, ιB, i1, i2, i3, i4, S, hlt⟩

/-- Strategies indexed by `Fin dA`, `Fin dB` suffice. -/
theorem exists_qStrategy_fin_gt {c : ℝ} (hc : 0 ≤ c) (h : c < G.qValue) :
    ∃ (dA dB : ℕ) (S : QStrategy X Y A B (Fin dA) (Fin dB)), c < G.winProb S.corr := by
  obtain ⟨ιA, ιB, _, _, _, _, S, hS⟩ := G.exists_qStrategy_gt hc h
  exact ⟨_, _, S.reindex (Fintype.equivFin ιA) (Fintype.equivFin ιB),
    by rwa [QStrategy.corr_reindex]⟩

theorem qValue_nonneg : 0 ≤ G.qValue := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, S, rfl⟩
  exact G.winProb_nonneg S.corr_isProb

theorem qValue_le_one : G.qValue ≤ 1 := by
  exact G.qValue_le zero_le_one fun _ _ _ _ _ _ S => G.winProb_le_one S.corr_isProb

/-! ### The commuting-operator value -/

theorem le_coValue {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) : G.winProb S.corr ≤ G.coValue := by
  refine le_csSup ⟨1, ?_⟩ ⟨H, inferInstance, inferInstance, inferInstance, S, rfl⟩
  rintro _ ⟨_, _, _, _, S', rfl⟩
  exact G.winProb_le_one S'.corr_isProb

theorem coValue_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : CoStrategy X Y A B H), G.winProb S.corr ≤ c) : G.coValue ≤ c := by
  refine Real.sSup_le ?_ hc
  rintro _ ⟨H, _, _, _, S, rfl⟩
  exact h H S

theorem coValue_nonneg : 0 ≤ G.coValue := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, S, rfl⟩
  exact G.winProb_nonneg S.corr_isProb

theorem coValue_le_one : G.coValue ≤ 1 := by
  exact G.coValue_le zero_le_one fun _ _ _ _ S => G.winProb_le_one S.corr_isProb

/-! ### Comparing the values -/

/-- The one-dimensional POVM that always answers `a₀`. -/
noncomputable def _root_.MIPStar.POVM.const {A : Type*} [Fintype A] [DecidableEq A] (a₀ : A) :
    POVM A Unit where
  E a := if a₀ = a then 1 else 0
  posSemidef a := by
    split_ifs
    · exact PosSemidef.one
    · exact PosSemidef.zero
  sum_eq_one := by simp

/-- The tensor-product strategy on `ℂ ⊗ ℂ` realising the deterministic strategy `(f, g)`. -/
noncomputable def _root_.MIPStar.QStrategy.ofDet (f : X → A) (g : Y → B) :
    QStrategy X Y A B Unit Unit := by
  classical exact
  { ψ := fun _ => 1
    norm_ψ := by simp [dotProduct]
    alice := fun x => POVM.const (f x)
    bob := fun y => POVM.const (g y) }

/-- The strategy `QStrategy.ofDet f g` has the deterministic correlation of `(f, g)`. -/
theorem _root_.MIPStar.QStrategy.corr_ofDet (f : X → A) (g : Y → B) :
    (QStrategy.ofDet f g).corr = detCorr f g := by
  classical
  funext x y a b
  simp only [QStrategy.corr, QStrategy.ofDet, POVM.const, detCorr]
  by_cases ha : f x = a <;> by_cases hb : g y = b <;>
    simp [ha, hb, dotProduct, mulVec, kroneckerMap_apply]



/-- Sums commute with `⊗ₖ 1`. -/
theorem _root_.MIPStar.sum_kronecker_one' {α ι κ : Type*} [Fintype α] [DecidableEq κ]
    (E : α → Matrix ι ι ℂ) : ∑ a, E a ⊗ₖ (1 : Matrix κ κ ℂ) = (∑ a, E a) ⊗ₖ 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Sums commute with `1 ⊗ₖ`. -/
theorem _root_.MIPStar.one_kronecker_sum' {α ι κ : Type*} [Fintype α] [DecidableEq ι]
    (F : α → Matrix κ κ ℂ) : ∑ b, (1 : Matrix ι ι ℂ) ⊗ₖ F b = 1 ⊗ₖ (∑ b, F b) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The operator of a positive semidefinite matrix on Euclidean space is positive. -/
theorem _root_.MIPStar.isPositive_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) : (toEuclideanCLM (n := n) (𝕜 := ℂ) M).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
    (by rw [coe_toEuclideanCLM_eq_toEuclideanLin]; exact isPositive_toEuclideanLin_iff.mpr hM)

/-- A tensor-product strategy as a commuting-operator strategy on `ℂ^(ιA × ιB)`. -/
noncomputable def _root_.MIPStar.QStrategy.toCo {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) :
    CoStrategy X Y A B (EuclideanSpace ℂ (ιA × ιB)) where
  ψ := WithLp.toLp 2 S.ψ
  norm_ψ := by
    set v : EuclideanSpace ℂ (ιA × ιB) := WithLp.toLp 2 S.ψ
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have h' : ‖v‖ ^ 2 = 1 := by
      have h2 := congrArg Complex.re h
      simp only [v, S.norm_ψ, Complex.one_re] at h2
      rw [h2]; norm_cast
    nlinarith [norm_nonneg v]
  alice x a :=
    toEuclideanCLM (n := ιA × ιB) (𝕜 := ℂ) ((S.alice x).E a ⊗ₖ (1 : Matrix ιB ιB ℂ))
  bob y b :=
    toEuclideanCLM (n := ιA × ιB) (𝕜 := ℂ) ((1 : Matrix ιA ιA ℂ) ⊗ₖ (S.bob y).E b)
  alice_pos x a :=
    isPositive_toEuclideanCLM (((S.alice x).posSemidef a).kronecker PosSemidef.one)
  bob_pos y b :=
    isPositive_toEuclideanCLM (PosSemidef.one.kronecker ((S.bob y).posSemidef b))
  alice_sum x := by
    rw [← map_sum, sum_kronecker_one', (S.alice x).sum_eq_one, one_kronecker_one, map_one]
  bob_sum y := by
    rw [← map_sum, one_kronecker_sum', (S.bob y).sum_eq_one, one_kronecker_one, map_one]
  comm x y a b := by
    rw [← map_mul, ← map_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul,
      mul_one, one_mul]

/-- The commuting-operator realisation of a tensor-product strategy has the same correlation. -/
theorem _root_.MIPStar.QStrategy.corr_toCo {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] (S : QStrategy X Y A B ιA ιB) : S.toCo.corr = S.corr := by
  funext x y a b
  simp only [CoStrategy.corr, QStrategy.toCo, QStrategy.corr, toEuclideanCLM_toLp,
    EuclideanSpace.inner_eq_star_dotProduct, mulVec_mulVec, ← mul_kronecker_mul, mul_one,
    one_mul]
  rw [dotProduct_comm]

theorem cValue_le_qValue : G.cValue ≤ G.qValue := by
  refine G.cValue_le G.qValue_nonneg fun f g => ?_
  rw [← QStrategy.corr_ofDet]
  exact G.le_qValue _

theorem qValue_le_coValue : G.qValue ≤ G.coValue := by
  refine G.qValue_le G.coValue_nonneg fun ιA ιB _ _ _ _ S => ?_
  rw [← QStrategy.corr_toCo]
  exact G.le_coValue _

/-! ### Extra API -/

/-- The entangled value is a supremum over strategies indexed by `Fin dA` and `Fin dB`. -/
theorem qValue_eq_sSup_fin : G.qValue =
    sSup {v | ∃ (dA dB : ℕ) (S : QStrategy X Y A B (Fin dA) (Fin dB)), G.winProb S.corr = v} := by
  unfold qValue
  congr 1
  ext v
  constructor
  · rintro ⟨ιA, ιB, _, _, _, _, S, rfl⟩
    exact ⟨_, _, S.reindex (Fintype.equivFin ιA) (Fintype.equivFin ιB),
      by rw [QStrategy.corr_reindex]⟩
  · rintro ⟨dA, dB, S, rfl⟩
    exact ⟨Fin dA, Fin dB, inferInstance, inferInstance, inferInstance, inferInstance, S, rfl⟩

end Game

namespace CGame

/-- The weights of `C.toGame`. -/
@[simp]
theorem toGame_w (C : CGame) (x : Fin C.nX) (y : Fin C.nY) :
    C.toGame.w x y = (C.weight x y : ℝ) := rfl

/-- The predicate of `C.toGame`. -/
@[simp]
theorem toGame_V (C : CGame) (x : Fin C.nX) (y : Fin C.nY) (a : Fin C.nA) (b : Fin C.nB) :
    C.toGame.V x y a b = decide ((x.1, y.1, a.1, b.1) ∈ C.wins) := rfl

end CGame

end MIPStar
