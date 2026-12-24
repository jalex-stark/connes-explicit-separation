import Connes.I3322.Chain

/-!
# Reflections on `ℓ²(ℤ)` that pair neighbouring sites

An involution `σ` of `ℤ` and real coefficients `p`, `q` with `p ∘ σ = -p`, `q ∘ σ = q` and
`p² + q² = 1` give the self-adjoint unitary `e_i ↦ p_i e_i + q_i e_{σ i}`.
-/

namespace MIPStar.I3322

open scoped InnerProductSpace ENNReal lp

noncomputable section

/-- Square-summable complex sequences on `ℤ`. -/
abbrev L2 : Type := ℓ²(ℤ, ℂ)

theorem L2.summable (v : L2) : Summable fun i => ‖v i‖ ^ 2 := by
  have := (lp.memℓp v).summable (p := 2) (by norm_num)
  simpa using this

theorem L2.norm_sq (v : L2) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simpa using this

theorem L2.mem {f : ℤ → ℂ} (h : Summable fun i => ‖f i‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using h)

/-- The data of a reflection. -/
structure Rd where
  /-- The pairing of sites. -/
  σ : ℤ → ℤ
  /-- Diagonal coefficients. -/
  p : ℤ → ℝ
  /-- Exchange coefficients. -/
  q : ℤ → ℝ
  invol : ∀ i, σ (σ i) = i
  p_σ : ∀ i, p (σ i) = -p i
  q_σ : ∀ i, q (σ i) = q i
  sq : ∀ i, p i ^ 2 + q i ^ 2 = 1

namespace Rd

variable (r : Rd)

/-- The involution as a permutation. -/
def e : ℤ ≃ ℤ := Function.Involutive.toPerm r.σ r.invol

theorem bound (v : ℤ → ℂ) (i : ℤ) :
    ‖(r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i)‖ ^ 2 ≤ 2 * (‖v i‖ ^ 2 + ‖v (r.σ i)‖ ^ 2) := by
  have h := r.sq i
  have hp : |r.p i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (r.q i)])
  have hq : |r.q i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (r.p i)])
  have t : ‖(r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i)‖ ≤ ‖v i‖ + ‖v (r.σ i)‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (by assumption)
  calc _ ≤ (‖v i‖ + ‖v (r.σ i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) t 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖v i‖ - ‖v (r.σ i)‖)]

theorem summable_σ (v : L2) : Summable fun i => ‖v (r.σ i)‖ ^ 2 :=
  r.e.summable_iff.mpr v.summable

/-- The reflection. -/
def op : L2 →L[ℂ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun i => (r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i),
        L2.mem (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (r.bound v)
          ((v.summable.add (r.summable_σ v)).mul_left 2))⟩
      map_add' := fun v w => by
        ext i
        change (r.p i : ℂ) * (v i + w i) + (r.q i : ℂ) * (v (r.σ i) + w (r.σ i)) =
          ((r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i)) +
            ((r.p i : ℂ) * w i + (r.q i : ℂ) * w (r.σ i))
        ring
      map_smul' := fun z v => by
        ext i
        change (r.p i : ℂ) * (z * v i) + (r.q i : ℂ) * (z * v (r.σ i)) =
          z * ((r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i))
        ring } 2 fun v => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [L2.norm_sq, mul_pow, L2.norm_sq]
    have h : ∑' i, ‖v (r.σ i)‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := r.e.tsum_eq fun i => ‖v i‖ ^ 2
    calc _ ≤ ∑' i, 2 * (‖v i‖ ^ 2 + ‖v (r.σ i)‖ ^ 2) :=
          Summable.tsum_le_tsum (r.bound v)
            (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (r.bound v)
              ((v.summable.add (r.summable_σ v)).mul_left 2))
            ((v.summable.add (r.summable_σ v)).mul_left 2)
      _ = _ := by rw [tsum_mul_left, v.summable.tsum_add (r.summable_σ v), h]; ring

theorem op_apply (v : L2) (i : ℤ) :
    r.op v i = (r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i) := rfl

theorem op_op : r.op * r.op = 1 := by
  ext v i
  change (r.p i : ℂ) * ((r.p i : ℂ) * v i + (r.q i : ℂ) * v (r.σ i)) +
    (r.q i : ℂ) * ((r.p (r.σ i) : ℂ) * v (r.σ i) + (r.q (r.σ i) : ℂ) * v (r.σ (r.σ i))) = v i
  rw [r.p_σ, r.q_σ, r.invol]
  have h : (r.p i : ℂ) ^ 2 + (r.q i : ℂ) ^ 2 = 1 := by exact_mod_cast r.sq i
  push_cast
  linear_combination v i * h

theorem op_sa : IsSelfAdjoint r.op := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  change ⟪r.op v, w⟫_ℂ = ⟪v, r.op w⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have b (f : ℤ → ℝ) (hf : ∀ i, |f i| ≤ 1) (v w : ℤ → ℂ) (hv : Summable fun i => ‖v i‖ ^ 2)
      (hw : Summable fun i => ‖w i‖ ^ 2) :
      Summable fun i => (f i : ℂ) * (starRingEnd ℂ (v i) * w i) := by
    refine Summable.of_norm_bounded (hv.add hw) fun i => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj, Real.norm_eq_abs]
    have := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (v i)) (norm_nonneg (w i))) (hf i)
    nlinarith [sq_nonneg (‖v i‖ - ‖w i‖), sq_nonneg (‖v i‖), sq_nonneg ‖w i‖]
  have hp (i) : |r.p i| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (r.q i), r.sq i])
  have hq (i) : |r.q i| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (r.p i), r.sq i])
  have S1 := b r.p hp v w v.summable w.summable
  have S2 := b r.q hq (fun i => v (r.σ i)) w (r.summable_σ v) w.summable
  have S3 := b r.q hq v (fun i => w (r.σ i)) v.summable (r.summable_σ w)
  have e1 : ∀ i, ⟪r.op v i, w i⟫_ℂ = (r.p i : ℂ) * (starRingEnd ℂ (v i) * w i) +
      (r.q i : ℂ) * (starRingEnd ℂ (v (r.σ i)) * w i) := fun i => by
    rw [op_apply, RCLike.inner_apply]; simp only [map_add, map_mul, Complex.conj_ofReal]; ring
  have e2 : ∀ i, ⟪v i, r.op w i⟫_ℂ = (r.p i : ℂ) * (starRingEnd ℂ (v i) * w i) +
      (r.q i : ℂ) * (starRingEnd ℂ (v i) * w (r.σ i)) := fun i => by
    rw [op_apply, RCLike.inner_apply]; ring
  rw [tsum_congr e1, tsum_congr e2, S1.tsum_add S2, S1.tsum_add S3]
  congr 1
  rw [← r.e.tsum_eq]
  refine tsum_congr fun i => ?_
  change (r.q (r.σ i) : ℂ) * (starRingEnd ℂ (v (r.σ (r.σ i))) * w (r.σ i)) = _
  rw [r.q_σ, r.invol]

/-- The matrix entries of the reflection. -/
def ent (i j : ℤ) : ℝ := (if i = j then r.p j else 0) + if i = r.σ j then r.q j else 0

/-- The standard basis vectors. -/
def _root_.MIPStar.I3322.bv (i : ℤ) : L2 := lp.single 2 i 1

theorem _root_.MIPStar.I3322.bv_apply (i j : ℤ) : bv j i = if i = j then 1 else 0 := by
  rw [bv, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem _root_.MIPStar.I3322.inner_bv (i : ℤ) (v : L2) : ⟪bv i, v⟫_ℂ = v i := by
  rw [bv, lp.inner_single_left]; simp

theorem _root_.MIPStar.I3322.bv_orthonormal : Orthonormal ℂ bv := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_bv, bv_apply]

theorem inner_op (i j : ℤ) : ⟪bv i, r.op (bv j)⟫_ℂ = (r.ent i j : ℂ) := by
  rw [inner_bv, op_apply, bv_apply, bv_apply, ent]
  have h : r.σ i = j ↔ i = r.σ j :=
    ⟨fun h => by rw [← h, r.invol], fun h => by rw [h, r.invol]⟩
  simp only [h]
  have e1 : (r.p i : ℂ) * (if i = j then 1 else 0) = ((if i = j then r.p j else 0 : ℝ) : ℂ) := by
    split_ifs with h1
    · rw [h1, mul_one]
    · simp
  have e2 : (r.q i : ℂ) * (if i = r.σ j then 1 else 0) =
      ((if i = r.σ j then r.q j else 0 : ℝ) : ℂ) := by
    split_ifs with h1
    · rw [h1, r.q_σ, mul_one]
    · simp
  rw [e1, e2, Complex.ofReal_add]

/-- The two spectral projections, `true` for the eigenvalue `1`. -/
def eff (a : Bool) : L2 →L[ℂ] L2 := (1 / 2 : ℝ) • (1 + (if a then (1 : ℝ) else -1) • r.op)

theorem eff_sa (a : Bool) : IsSelfAdjoint (r.eff a) :=
  IsSelfAdjoint.smul (.all _) ((IsSelfAdjoint.one _).add (IsSelfAdjoint.smul (.all _) r.op_sa))

theorem eff_mul (a : Bool) : r.eff a * r.eff a = r.eff a := by
  cases a <;>
  · simp only [eff, smul_mul_smul_comm, mul_add, add_mul, mul_one, one_mul, r.op_op]
    simp only [if_true, Bool.false_eq_true, if_false]
    module

theorem eff_pos (a : Bool) : (r.eff a).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← r.eff_mul a]
  exact (r.eff_sa a).mul_self_nonneg

theorem eff_sum : ∑ a, r.eff a = 1 := by
  simp only [Fintype.sum_bool, eff, if_true, Bool.false_eq_true, if_false]
  module

/-- The matrix entries of the projections. -/
def effEnt (a : Bool) (i j : ℤ) : ℝ :=
  1 / 2 * ((if i = j then 1 else 0) + (if a then 1 else -1) * r.ent i j)

theorem inner_eff (a : Bool) (i j : ℤ) : ⟪bv i, r.eff a (bv j)⟫_ℂ = (r.effEnt a i j : ℂ) := by
  have h : ⟪bv i, bv j⟫_ℂ = if i = j then 1 else 0 := by rw [inner_bv, bv_apply]
  simp only [eff, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, ← Complex.coe_smul, inner_smul_right, inner_add_right, h,
    inner_op, effEnt]
  split_ifs <;> simp

end Rd

end

end MIPStar.I3322
