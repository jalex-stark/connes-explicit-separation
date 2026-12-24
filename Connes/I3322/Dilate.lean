import Connes.I3322.Parts
import LeanMipstar.Game.Basic

/-!
# From measurements to reflections

A self-adjoint contraction `a` is a corner of the reflection `[[a, r], [r, -a]]` with
`r = √(1-a²)`. Doing this for one party at a time keeps the other party's operators commuting.
The Bell functional and its bounds for commuting strategies follow.
-/

namespace MIPStar.I3322

open scoped InnerProductSpace
open Finset

noncomputable section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A two by two block operator on `H ⊕ H`. -/
def blk (A B C D : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((A ∘L .fst ℂ H H + B ∘L .snd ℂ H H).prod (C ∘L .fst ℂ H H + D ∘L .snd ℂ H H)) ∘L
      (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

omit [CompleteSpace H] in
theorem blk_fst (A B C D : H →L[ℂ] H) (v : WithLp 2 (H × H)) :
    (blk A B C D v).fst = A v.fst + B v.snd := rfl

omit [CompleteSpace H] in
theorem blk_snd (A B C D : H →L[ℂ] H) (v : WithLp 2 (H × H)) :
    (blk A B C D v).snd = C v.fst + D v.snd := rfl

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem ext2 {v w : WithLp 2 (H × H)} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

omit [CompleteSpace H] in
theorem blk_mul (A B C D A' B' C' D' : H →L[ℂ] H) :
    blk A B C D * blk A' B' C' D' =
      blk (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext v
  refine ext2 ?_ ?_ <;>
  · simp only [ContinuousLinearMap.mul_apply, blk_fst, blk_snd, ContinuousLinearMap.add_apply,
      map_add]
    abel

omit [CompleteSpace H] in
theorem blk_one : blk (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  ext v
  refine ext2 ?_ ?_ <;> simp [blk_fst, blk_snd]

theorem blk_sa {A B D : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hD : IsSelfAdjoint D) : IsSelfAdjoint (blk A B B D) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪blk A B B D v, w⟫_ℂ = ⟪v, blk A B B D w⟫_ℂ
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(blk A B B D v).fst, w.fst⟫_ℂ + ⟪(blk A B B D v).snd, w.snd⟫_ℂ =
    ⟪v.fst, (blk A B B D w).fst⟫_ℂ + ⟪v.snd, (blk A B B D w).snd⟫_ℂ
  simp only [blk_fst, blk_snd, inner_add_left, inner_add_right, inner_sa hA, inner_sa hB,
    inner_sa hD]
  ring

/-- Two commuting triples of self-adjoint contractions. -/
structure Con (ψ : H) (a b : Fin 3 → H →L[ℂ] H) : Prop where
  unit : ‖ψ‖ = 1
  a_sa : ∀ x, IsSelfAdjoint (a x)
  b_sa : ∀ y, IsSelfAdjoint (b y)
  a_le : ∀ x, ‖a x‖ ≤ 1
  b_le : ∀ y, ‖b y‖ ≤ 1
  comm : ∀ x y, Commute (a x) (b y)

theorem Con.symm {ψ : H} {a b : Fin 3 → H →L[ℂ] H} (h : Con ψ a b) : Con ψ b a :=
  ⟨h.unit, h.b_sa, h.a_sa, h.b_le, h.a_le, fun x y => (h.comm y x).symm⟩

theorem Con.dilate {ψ : H} {a b : Fin 3 → H →L[ℂ] H} (h : Con ψ a b) :
    ∃ (ψ' : WithLp 2 (H × H)) (a' b' : Fin 3 → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
      Con ψ' a' b' ∧ (∀ x, a' x * a' x = 1) ∧
      ((∀ y, b y * b y = 1) → ∀ y, b' y * b' y = 1) ∧
      (∀ x, Ex ψ' (a' x) = Ex ψ (a x)) ∧ (∀ y, Ex ψ' (b' y) = Ex ψ (b y)) ∧
      ∀ x y, Ex ψ' (a' x * b' y) = Ex ψ (a x * b y) := by
  let g : ℝ → ℝ := fun z => √(1 - z ^ 2)
  have hg : Continuous g := by fun_prop
  let r : Fin 3 → H →L[ℂ] H := fun x => cfc g (a x)
  have rsa (x) : IsSelfAdjoint (r x) := cfc_predicate _ _
  have rr (x) : a x * a x + r x * r x = 1 := by
    have e1 : a x * a x = cfc (fun z : ℝ => z ^ 2) (a x) := by
      have := h.a_sa x
      rw [cfc_pow (fun z : ℝ => z) 2 (a x), cfc_id' ℝ (a x), sq]
    have := h.a_sa x
    simp only [r]
    rw [e1, ← cfc_mul g g (a x) hg.continuousOn hg.continuousOn,
      ← cfc_add (a x) (fun z : ℝ => z ^ 2) (fun z => g z * g z) (by fun_prop) (by fun_prop),
      ← cfc_one ℝ (a x)]
    refine cfc_congr fun z hz => ?_
    have := spec_subset (h.a_le x) hz
    simp only [g, Pi.one_apply]
    rw [Real.mul_self_sqrt (by nlinarith [this.1, this.2])]; ring
  have ar (x) : Commute (a x) (r x) := ((h.a_sa x).commute_cfc (Commute.refl _) g).symm
  have rb (x y) : Commute (r x) (b y) := (h.a_sa x).commute_cfc (h.comm x y) g
  let a' : Fin 3 → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := fun x =>
    blk (a x) (r x) (r x) (-a x)
  let b' : Fin 3 → WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := fun y => blk (b y) 0 0 (b y)
  have asa (x) : IsSelfAdjoint (a' x) := blk_sa (h.a_sa x) (rsa x) (h.a_sa x).neg
  have asq (x) : a' x * a' x = 1 := by
    simp only [a']
    rw [blk_mul, rr, ← blk_one]
    congr 1
    · rw [mul_neg, (ar x).eq]; abel
    · rw [neg_mul, (ar x).eq]; abel
    · rw [neg_mul_neg, add_comm, rr]
  let ψ' : WithLp 2 (H × H) := WithLp.toLp 2 (ψ, 0)
  have ex (A B C D : H →L[ℂ] H) : Ex ψ' (blk A B C D) = Ex ψ A := by
    unfold Ex
    rw [WithLp.prod_inner_apply]
    change (⟪ψ, A ψ + B 0⟫_ℂ + ⟪(0 : H), C ψ + D 0⟫_ℂ).re = _
    simp
  refine ⟨ψ', a', b', ⟨?_, asa, fun y => blk_sa (h.b_sa y) (.zero _) (h.b_sa y),
    fun x => norm_refl_le (asa x) (asq x), fun y => ?_, fun x y => ?_⟩, asq, fun hb y => ?_,
    fun x => ex _ _ _ _, fun y => ex _ _ _ _, fun x y => ?_⟩
  · rw [WithLp.norm_toLp_fst]; exact h.unit
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    have n (w : H) : ‖b y w‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (((b y).le_opNorm w).trans
        (mul_le_of_le_one_left (norm_nonneg _) (h.b_le y))) 2
    have e1 : (b' y v).fst = b y v.fst := by simp [b', blk_fst]
    have e2 : (b' y v).snd = b y v.snd := by simp [b', blk_snd]
    rw [e1, e2]
    exact add_le_add (n _) (n _)
  · change a' x * b' y = b' y * a' x
    simp only [a', b', blk_mul, mul_zero, zero_mul, add_zero, zero_add, (h.comm x y).eq,
      (rb x y).eq, neg_mul, mul_neg, neg_zero]
  · simp only [b', blk_mul, mul_zero, zero_mul, add_zero, zero_add, hb, blk_one]
  · simp only [a', b', blk_mul, mul_zero, add_zero, ex]

theorem Con.exists_refl {ψ : H} {a b : Fin 3 → H →L[ℂ] H} (h : Con ψ a b) :
    ∃ (ψ' : WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)))
      (a' b' : Fin 3 → WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H)) →L[ℂ]
        WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))),
      Refl ψ' a' b' ∧ val ψ' a' b' = val ψ a b := by
  obtain ⟨ψ₁, a₁, b₁, h₁, s₁, _, e₁, e₂, e₃⟩ := h.dilate
  obtain ⟨ψ₂, b₂, a₂, h₂, s₂, s₃, f₁, f₂, f₃⟩ := h₁.symm.dilate
  refine ⟨ψ₂, a₂, b₂, ⟨h₂.unit, h₂.b_sa, h₂.a_sa, s₃ s₁, s₂, fun x y => (h₂.comm y x).symm⟩, ?_⟩
  have e (x y) : Ex ψ₂ (a₂ x * b₂ y) = Ex ψ (a x * b y) := by
    rw [← (h₂.comm y x).eq, f₃, ← (h₁.comm x y).eq, e₃]
  unfold val
  simp only [e, f₁, f₂, e₁, e₂]

/-! ### The Bell functional -/

/-- The `I₃₃₂₂` functional
`-A₂ - B₁ - 2B₂ + A₁B₁ + A₁B₂ + A₂B₁ + A₂B₂ - A₁B₃ + A₂B₃ - A₃B₁ + A₃B₂`,
where `A_x`, `B_y` and `A_xB_y` are the probabilities of the outcome `true` and questions are
numbered from `0`. The marginal of one party is read off with question `0` of the other. -/
def bell (p : Corr (Fin 3) (Fin 3) Bool Bool) : ℝ :=
  -(∑ b, p 1 0 true b) - (∑ a, p 0 0 a true) - 2 * (∑ a, p 0 1 a true)
    + p 0 0 true true + p 0 1 true true + p 1 0 true true + p 1 1 true true
    - p 0 2 true true + p 1 2 true true - p 2 0 true true + p 2 1 true true

/-- The observable of a two-outcome measurement. -/
def obs (E : Bool → H →L[ℂ] H) : H →L[ℂ] H := (2 : ℝ) • E true - 1

theorem obs_sa {E : Bool → H →L[ℂ] H} (h : ∀ i, (E i).IsPositive) :
    IsSelfAdjoint (obs E) :=
  (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (h true).isSelfAdjoint).sub (.one _)

theorem obs_norm {E : Bool → H →L[ℂ] H} (h : ∀ i, (E i).IsPositive) (h1 : ∑ i, E i = 1) :
    ‖obs E‖ ≤ 1 := by
  have e : E false = 1 - E true := by
    rw [← h1]; simp
  have h0 (i) : 0 ≤ E i := (ContinuousLinearMap.nonneg_iff_isPositive _).2 (h i)
  have sq0 : 0 ≤ obs E * obs E := (obs_sa h).mul_self_nonneg
  have sq1 : obs E * obs E ≤ 1 := by
    have t1 := (h true).isSelfAdjoint.conjugate_nonneg (h0 false)
    have t2 := (h false).isSelfAdjoint.conjugate_nonneg (h0 true)
    have t3 := smul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (add_nonneg t1 t2)
    rw [← sub_nonneg]
    convert t3 using 1
    rw [e, obs]
    simp only [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
    module
  have := (CStarAlgebra.norm_le_one_iff_of_nonneg _ sq0).2 sq1
  rw [(obs_sa h).norm_mul_self] at this
  nlinarith [norm_nonneg (obs E)]

/-- The Bell functional of a commuting strategy in terms of its observables. -/
theorem bell_co (S : CoStrategy (Fin 3) (Fin 3) Bool Bool H) :
    bell S.corr = val S.ψ (fun x => obs (S.alice x)) (fun y => obs (S.bob y)) := by
  have c (x y a b) : S.corr x y a b = Ex S.ψ (S.alice x a * S.bob y b) := rfl
  have m1 (x y) : ∑ b, S.corr x y true b = Ex S.ψ (S.alice x true) := by
    simp only [c]; rw [← Ex_sum, ← mul_sum, S.bob_sum, mul_one]
  have m2 (x y) : ∑ a, S.corr x y a true = Ex S.ψ (S.bob y true) := by
    simp only [c]; rw [← Ex_sum, ← sum_mul, S.alice_sum, one_mul]
  have o : Ex S.ψ 1 = 1 := by rw [Ex_one, S.norm_ψ, one_pow]
  unfold bell val
  rw [m1, m2, m2]
  simp only [c, obs, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, Ex_sub, Ex_smul, o]
  ring

theorem co_con (S : CoStrategy (Fin 3) (Fin 3) Bool Bool H) :
    Con S.ψ (fun x => obs (S.alice x)) (fun y => obs (S.bob y)) where
  unit := S.norm_ψ
  a_sa x := obs_sa (S.alice_pos x)
  b_sa y := obs_sa (S.bob_pos y)
  a_le x := obs_norm (S.alice_pos x) (S.alice_sum x)
  b_le y := obs_norm (S.bob_pos y) (S.bob_sum y)
  comm x y := by
    have : Commute (S.alice x true) (S.bob y true) := S.comm x y true true
    exact (((this.smul_left _).sub_left (Commute.one_left _)).smul_right _).sub_right
      (Commute.one_right _)

/-- Any bound for decreasing chains bounds every commuting-operator strategy. -/
theorem bell_co_le (S : CoStrategy (Fin 3) (Fin 3) Bool Bool H) {m : ℝ} (hm : 1 / 4 ≤ m)
    (hB : Bd (Cls (Set.Icc (-1) 1)) m) : bell S.corr ≤ m := by
  obtain ⟨_, _, _, R, e⟩ := (co_con S).exists_refl
  rw [bell_co, ← e]
  exact R.val_le hm hB

/-- In finite dimension the labels may be taken from one finite set. -/
theorem bell_co_le_finite [FiniteDimensional ℂ H] (S : CoStrategy (Fin 3) (Fin 3) Bool Bool H) :
    ∃ T : Set ℝ, T.Finite ∧ T ⊆ Set.Icc (-1) 1 ∧
      ∀ m, 1 / 4 ≤ m → Bd (Cls T) m → bell S.corr ≤ m := by
  obtain ⟨_, _, _, R, e⟩ := (co_con S).exists_refl
  rw [bell_co, ← e]
  haveI : FiniteDimensional ℂ (WithLp 2 (H × H)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℂ (WithLp 2 (WithLp 2 (H × H) × WithLp 2 (H × H))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toLinearEquiv.finiteDimensional
  exact R.val_le_finite

end

end MIPStar.I3322
