import Connes.I3322.Table

/-!
# From commuting observables to tables

With `Z = (a₀+a₁)/2` and `X = (a₁-a₀)/2` one has `Z² + X² = 1` and `XZ = -ZX` on each side.
A partition of the spectrum of the two operators `Z` gives a table of probabilities whose
functional bounds the value.
-/

namespace MIPStar.I3322

open scoped InnerProductSpace
open Finset

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real part of the expectation of `T` in the state `ψ`. -/
def Ex (ψ : H) (T : H →L[ℂ] H) : ℝ := (⟪ψ, T ψ⟫_ℂ).re

section Ex

variable (ψ : H)

omit [CompleteSpace H] in
theorem Ex_add (S T : H →L[ℂ] H) : Ex ψ (S + T) = Ex ψ S + Ex ψ T := by simp [Ex]

omit [CompleteSpace H] in
theorem Ex_sub (S T : H →L[ℂ] H) : Ex ψ (S - T) = Ex ψ S - Ex ψ T := by simp [Ex]

omit [CompleteSpace H] in
theorem Ex_smul (r : ℝ) (T : H →L[ℂ] H) : Ex ψ (r • T) = r * Ex ψ T := by
  rw [Ex, ContinuousLinearMap.smul_apply, ← Complex.coe_smul, inner_smul_right,
    Complex.re_ofReal_mul, Ex]

omit [CompleteSpace H] in
theorem Ex_sum {κ : Type*} (t : Finset κ) (T : κ → H →L[ℂ] H) :
    Ex ψ (∑ k ∈ t, T k) = ∑ k ∈ t, Ex ψ (T k) := by
  simp [Ex, ContinuousLinearMap.sum_apply]

omit [CompleteSpace H] in
theorem Ex_one : Ex ψ 1 = ‖ψ‖ ^ 2 := by
  rw [Ex, ContinuousLinearMap.one_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ

omit [CompleteSpace H] in
theorem abs_Ex_le (hψ : ‖ψ‖ = 1) (T : H →L[ℂ] H) : |Ex ψ T| ≤ ‖T‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := T.le_opNorm ψ
  rw [hψ, mul_one] at this
  rwa [hψ, one_mul]

theorem inner_sa {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) (u v : H) : ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ :=
  hS.isSymmetric u v

theorem Ex_mul_self {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) : Ex ψ (S * S) = ‖S ψ‖ ^ 2 := by
  rw [Ex, ContinuousLinearMap.mul_apply, ← inner_sa hS]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

omit [CompleteSpace H] in
theorem Ex_mono {S T : H →L[ℂ] H} (h : S ≤ T) : Ex ψ S ≤ Ex ψ T := by
  have := ((ContinuousLinearMap.le_def S T).1 h).re_inner_nonneg_right ψ
  have h2 := Ex_sub ψ T S
  change 0 ≤ Ex ψ (T - S) at this
  linarith

end Ex

/-! ### Functional calculus -/

theorem spec_subset {Z : H →L[ℂ] H} (hZ : ‖Z‖ ≤ 1) : spectrum ℝ Z ⊆ Set.Icc (-1) 1 := by
  intro x hx
  have h := spectrum.norm_le_norm_mul_of_mem hx
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖x‖ ≤ 1 := h.trans (by nlinarith [norm_nonneg Z, norm_nonneg (1 : H →L[ℂ] H)])
  exact abs_le.1 h2

/-- An operator that anticommutes with `Z` intertwines `f(Z)` and `f(-Z)`. -/
theorem anti_cfc {Z X : H →L[ℂ] H} (hZ : IsSelfAdjoint Z) (h1 : ‖Z‖ ≤ 1) (hX : X * Z = -(Z * X))
    {f : ℝ → ℝ} (hf : Continuous f) : X * cfc f Z = cfc (fun z => f (-z)) Z * X := by
  have hsp := spec_subset h1
  -- polynomials
  have mon (n : ℕ) : X * Z ^ n = (-1 : ℝ) ^ n • (Z ^ n * X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hX, mul_neg, ← mul_assoc,
        pow_succ, mul_smul, neg_one_smul, smul_neg]
  have pol (p : Polynomial ℝ) :
      X * cfc (fun z => p.eval z) Z = cfc (fun z => p.eval (-z)) Z * X := by
    have e (z : ℝ) : p.eval (-z) = (p.comp (-Polynomial.X)).eval z := by simp
    simp only [e]
    rw [cfc_polynomial p Z, cfc_polynomial (p.comp (-Polynomial.X)) Z]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, mul_add, add_mul, Polynomial.add_comp, hp (fun z => by simp),
        hq (fun z => by simp)]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, map_neg,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mon]
      rcases n.even_or_odd with h | h
      · rw [h.neg_one_pow, h.neg_pow, one_smul]
      · rw [h.neg_one_pow, h.neg_pow, neg_one_smul, neg_mul]
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  set δ := ε / (2 * (‖X‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn δ hδ0
  have a1 : ‖cfc f Z - cfc (fun z => p.eval z) Z‖ ≤ δ := by
    rw [← cfc_sub f (fun z => p.eval z) Z hf.continuousOn p.continuous.continuousOn]
    refine norm_cfc_le hδ0.le fun z hz => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hp z (hsp hz)).le
  have a2 : ‖cfc (fun z => f (-z)) Z - cfc (fun z => p.eval (-z)) Z‖ ≤ δ := by
    have c1 : ContinuousOn (fun z => f (-z)) (spectrum ℝ Z) := (hf.comp continuous_neg).continuousOn
    have c2 : ContinuousOn (fun z => p.eval (-z)) (spectrum ℝ Z) :=
      (p.continuous.comp continuous_neg).continuousOn
    rw [← cfc_sub (fun z => f (-z)) (fun z => p.eval (-z)) Z c1 c2]
    refine norm_cfc_le hδ0.le fun z hz => ?_
    have := hsp hz
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp (-z) ⟨by linarith [this.2], by linarith [this.1]⟩).le
  have e : X * cfc f Z - cfc (fun z => f (-z)) Z * X =
      X * (cfc f Z - cfc (fun z => p.eval z) Z) -
        (cfc (fun z => f (-z)) Z - cfc (fun z => p.eval (-z)) Z) * X := by
    rw [mul_sub, sub_mul, pol p]; abel
  rw [e]
  calc _ ≤ ‖X‖ * δ + δ * ‖X‖ := (norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (by gcongr)) ((norm_mul_le _ _).trans (by gcongr)))
    _ = ε * (‖X‖ / (‖X‖ + 1)) := by rw [hδ]; field_simp; ring
    _ ≤ ε := mul_le_of_le_one_right hε.le (by rw [div_le_one (by positivity)]; linarith)

/-! ### Partitions of the spectrum -/

/-- A partition of `T ⊆ [-1,1]`, symmetric under `z ↦ -z`, with sample points `x`. -/
structure Part (T : Set ℝ) (ε : ℝ) (ι : Type) [Fintype ι] [LinearOrder ι] where
  /-- The sample points. -/
  x : ι → ℝ
  strict : StrictMono x
  mem : ∀ k, x k ∈ Set.Icc (-1 : ℝ) 1
  /-- The square roots of the partition functions. -/
  f : ι → ℝ → ℝ
  cont : ∀ k, Continuous (f k)
  sum_sq : ∀ z ∈ T, ∑ k, f k z ^ 2 = 1
  near : ∀ k, ∀ z ∈ T, f k z ≠ 0 → |x k - z| ≤ ε
  /-- The reflection of the index set. -/
  ν : ι → ι
  invol : ∀ k, ν (ν k) = k
  x_ν : ∀ k, x (ν k) = -x k
  f_ν : ∀ k z, f k (-z) = f (ν k) z

section Side

variable {T : Set ℝ} {ε : ℝ} {ι : Type} [Fintype ι] [LinearOrder ι]

theorem Part.sum_near (P : Part T ε ι) {z : ℝ} (hz : z ∈ T) : |z - ∑ k, P.x k * P.f k z ^ 2| ≤ ε := by
  have e : z - ∑ k, P.x k * P.f k z ^ 2 = ∑ k, (z - P.x k) * P.f k z ^ 2 := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, P.sum_sq z hz, mul_one]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ k, ε * P.f k z ^ 2 := sum_le_sum fun k _ => by
        by_cases h : P.f k z = 0
        · simp [h]
        · rw [abs_mul, abs_of_nonneg (sq_nonneg (P.f k z)), abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (P.near k z hz h) (sq_nonneg _)
    _ = ε := by rw [← mul_sum, P.sum_sq z hz, mul_one]

variable {Z X W : H →L[ℂ] H} (P : Part T ε ι) (hZ : IsSelfAdjoint Z) (hT : spectrum ℝ Z ⊆ T)

include hZ hT in
theorem Part.sum_op : ∑ k, cfc (P.f k) Z * cfc (P.f k) Z = 1 := by
  have (k : ι) : cfc (P.f k) Z * cfc (P.f k) Z = cfc (fun z => P.f k z ^ 2) Z := by
    have := P.cont k
    rw [← cfc_mul (P.f k) (P.f k) Z this.continuousOn this.continuousOn]
    simp only [sq]
  simp only [this]
  rw [← cfc_sum_univ (fun k z => P.f k z ^ 2) Z
    (fun k => ((P.cont k).pow 2).continuousOn), ← cfc_one ℝ Z]
  exact cfc_congr fun z hz => by simpa using P.sum_sq z (hT hz)

include hZ hT in
theorem Part.norm_sub_le (hε : 0 ≤ ε) :
    ‖Z - ∑ k, P.x k • (cfc (P.f k) Z * cfc (P.f k) Z)‖ ≤ ε := by
  have (k : ι) : P.x k • (cfc (P.f k) Z * cfc (P.f k) Z) = cfc (fun z => P.x k * P.f k z ^ 2) Z := by
    have := P.cont k
    rw [← cfc_mul (P.f k) (P.f k) Z this.continuousOn this.continuousOn,
      ← cfc_const_mul (P.x k) (fun z => P.f k z * P.f k z) Z (by fun_prop)]
    simp only [sq]
  simp only [this]
  have hc (k : ι) : Continuous fun z => P.x k * P.f k z ^ 2 := continuous_const.mul ((P.cont k).pow 2)
  rw [← cfc_sum_univ (fun k z => P.x k * P.f k z ^ 2) Z (fun k => (hc k).continuousOn)]
  conv_lhs => enter [1, 1]; rw [← cfc_id ℝ Z]
  have hs : ContinuousOn (∑ k, fun z => P.x k * P.f k z ^ 2) (spectrum ℝ Z) := by
    have := (continuous_finset_sum univ fun k _ => hc k).continuousOn (s := spectrum ℝ Z)
    convert this using 1
    ext z; simp
  rw [← cfc_sub id _ Z continuousOn_id hs]
  refine norm_cfc_le hε fun z hz => ?_
  simpa using P.sum_near (hT hz)

include hT in
theorem Part.norm_le :
    ‖∑ k, P.x k • (cfc (P.f k) Z * cfc (P.f k) Z)‖ ≤ 1 := by
  have (k : ι) : P.x k • (cfc (P.f k) Z * cfc (P.f k) Z) = cfc (fun z => P.x k * P.f k z ^ 2) Z := by
    have := P.cont k
    rw [← cfc_mul (P.f k) (P.f k) Z this.continuousOn this.continuousOn,
      ← cfc_const_mul (P.x k) (fun z => P.f k z * P.f k z) Z (by fun_prop)]
    simp only [sq]
  simp only [this]
  have hc (k : ι) : Continuous fun z => P.x k * P.f k z ^ 2 := continuous_const.mul ((P.cont k).pow 2)
  rw [← cfc_sum_univ (fun k z => P.x k * P.f k z ^ 2) Z (fun k => (hc k).continuousOn)]
  refine norm_cfc_le zero_le_one fun z hz => ?_
  rw [Real.norm_eq_abs, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← P.sum_sq z (hT hz)]
  refine sum_le_sum fun k _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg (P.f k z))]
  exact mul_le_of_le_one_left (sq_nonneg _) (abs_le.2 (P.mem k))

include hZ hT in
/-- The coupling term: `W` is a contraction commuting with `Z` and `X`. -/
theorem Part.coupling (hTI : T ⊆ Set.Icc (-1) 1) (hε : 0 ≤ ε) (ψ : H) (hψ : ‖ψ‖ = 1)
    (hX : IsSelfAdjoint X)
    (h1 : ‖Z‖ ≤ 1) (hXZ : X * Z = -(Z * X)) (hsq : X * X = 1 - Z * Z) (hW : ‖W‖ ≤ 1)
    (c1 : Commute Z W) (c2 : Commute X W) :
    Ex ψ (X * W) ≤ ∑ k, s (P.x k) * (‖cfc (P.f k) Z ψ‖ * ‖cfc (P.f (P.ν k)) Z ψ‖) + √(2 * ε) := by
  set F : ι → H →L[ℂ] H := fun k => cfc (P.f k) Z with hF
  have Fsa (k : ι) : IsSelfAdjoint (F k) := cfc_predicate _ _
  have tot := P.sum_op hZ hT
  have hXF (k : ι) : X * F k = F (P.ν k) * X := by
    simp only [hF]; rw [anti_cfc hZ h1 hXZ (P.cont k)]
    congr 2; funext z; exact P.f_ν k z
  have cW (k : ι) : Commute (F k) W := hZ.commute_cfc c1 (P.f k)
  -- the norm of `X F ψ`
  have hn (k : ι) : ‖X (F k ψ)‖ ≤ (s (P.x k) + √(2 * ε)) * ‖F k ψ‖ := by
    have e1 : F k * (X * X) * F k = cfc (fun z => (1 - z ^ 2) * P.f k z ^ 2) Z := by
      have hc := P.cont k
      have ez : 1 - Z * Z = cfc (fun z : ℝ => 1 - z ^ 2) Z := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun z => z ^ 2) Z, cfc_const_one ℝ Z,
          cfc_pow (fun z : ℝ => z) 2 Z, cfc_id' ℝ Z, sq]
      rw [hsq, ez]
      simp only [hF]
      rw [← cfc_mul (P.f k) (fun z => 1 - z ^ 2) Z hc.continuousOn (by fun_prop),
        ← cfc_mul (fun z => P.f k z * (1 - z ^ 2)) (P.f k) Z (by fun_prop) hc.continuousOn]
      exact cfc_congr fun z _ => by ring
    have e2 : (s (P.x k) ^ 2 + 2 * ε) • (F k * F k) =
        cfc (fun z => (s (P.x k) ^ 2 + 2 * ε) * P.f k z ^ 2) Z := by
      have hc := P.cont k
      simp only [hF]
      rw [← cfc_mul (P.f k) (P.f k) Z hc.continuousOn hc.continuousOn,
        ← cfc_const_mul _ (fun z => P.f k z * P.f k z) Z (by fun_prop)]
      simp only [sq]
    have e3 : F k * (X * X) * F k ≤ (s (P.x k) ^ 2 + 2 * ε) • (F k * F k) := by
      have hc := P.cont k
      rw [e1, e2]
      refine cfc_mono (fun z hz => ?_) (by fun_prop) (by fun_prop)
      by_cases h0 : P.f k z = 0
      · simp [h0]
      · have h2 := abs_le.1 (P.near k z (hT hz) h0)
        have h3 := hTI (hT hz)
        have h4 := P.mem k
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [s_sq h4]
        have : (P.x k - z) * (P.x k + z) ≤ 2 * ε := by
          have a1 : |P.x k - z| ≤ ε := P.near k z (hT hz) h0
          have a2 : |P.x k + z| ≤ 2 := abs_le.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩
          calc _ ≤ |(P.x k - z) * (P.x k + z)| := le_abs_self _
            _ = |P.x k - z| * |P.x k + z| := abs_mul _ _
            _ ≤ ε * 2 := mul_le_mul a1 a2 (abs_nonneg _) hε
            _ = _ := by ring
        nlinarith
    have e4 : ‖X (F k ψ)‖ ^ 2 = Ex ψ (F k * (X * X) * F k) := by
      rw [Ex]
      simp only [ContinuousLinearMap.mul_apply]
      rw [← inner_sa (Fsa k), ← inner_sa hX]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    have e5 := Ex_mono ψ e3
    rw [← e4, Ex_smul, Ex_mul_self ψ (Fsa k)] at e5
    refine le_of_sq_le_sq ?_ (by have := s_nonneg (P.x k); positivity)
    refine e5.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := Real.sq_sqrt (show 0 ≤ 2 * ε by positivity)
    nlinarith [mul_nonneg (s_nonneg (P.x k)) (Real.sqrt_nonneg (2 * ε))]
  have term (k : ι) : Ex ψ (X * (F k * F k) * W) ≤
      s (P.x k) * (‖F k ψ‖ * ‖F (P.ν k) ψ‖) + √(2 * ε) * (‖F k ψ‖ * ‖F (P.ν k) ψ‖) := by
    have e : X * (F k * F k) * W = F (P.ν k) * (W * (X * F k)) := by
      calc _ = X * F k * (F k * W) := by simp only [mul_assoc]
        _ = F (P.ν k) * (X * W) * F k := by rw [hXF, (cW k).eq]; simp only [mul_assoc]
        _ = _ := by rw [c2.eq]; simp only [mul_assoc]
    rw [e, Ex, ContinuousLinearMap.mul_apply, ← inner_sa (Fsa _)]
    calc _ ≤ ‖F (P.ν k) ψ‖ * ‖W (X (F k ψ))‖ :=
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖F (P.ν k) ψ‖ * ((s (P.x k) + √(2 * ε)) * ‖F k ψ‖) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (hn k)) (norm_nonneg _)
          exact (W.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hW)
      _ = _ := by ring
  have hsum : ∑ k, ‖F k ψ‖ ^ 2 = 1 := by
    have := congrArg (Ex ψ) tot
    rw [Ex_sum, Ex_one, hψ] at this
    simp only [one_pow] at this
    rw [← this]
    exact sum_congr rfl fun k _ => (Ex_mul_self ψ (Fsa k)).symm
  have hcs : ∑ k, ‖F k ψ‖ * ‖F (P.ν k) ψ‖ ≤ 1 := by
    have h2 : ∑ k, ‖F (P.ν k) ψ‖ ^ 2 = 1 := by
      rw [← hsum]
      exact Equiv.sum_comp (Function.Involutive.toPerm P.ν P.invol) fun k => ‖F k ψ‖ ^ 2
    calc _ ≤ ∑ k, (‖F k ψ‖ ^ 2 + ‖F (P.ν k) ψ‖ ^ 2) / 2 :=
          sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖F k ψ‖ - ‖F (P.ν k) ψ‖)]
      _ = 1 := by rw [← sum_div, sum_add_distrib, hsum, h2]; norm_num
  calc Ex ψ (X * W) = ∑ k, Ex ψ (X * (F k * F k) * W) := by
        rw [← Ex_sum, ← sum_mul, ← mul_sum, tot, mul_one]
    _ ≤ _ := sum_le_sum fun k _ => term k
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add le_rfl (mul_le_of_le_one_right (Real.sqrt_nonneg _) hcs)

end Side

end

end MIPStar.I3322
