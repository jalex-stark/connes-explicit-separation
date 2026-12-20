import Connes.Dinur.BridgeWalsh.Norm

/-! The sharp one-projection inequality on a self-adjoint contraction. The
input need not have unit norm. The positive form used below is I minus the
contraction, with Cauchy proved directly by expanding a squared deviation. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι]

lemma form_cauchy {X : Op ι} (hs : Xᴴ = X) (hp : ∀ y, 0 ≤ ip y (X *ᵥ y))
    (x y : ι → ℂ) (hx : 0 < ip x (X *ᵥ x)) :
    ip y (X *ᵥ x) ^ 2 ≤ ip x (X *ᵥ x) * ip y (X *ᵥ y) := by
  have h := hp (ip x (X *ᵥ x) • y - ip y (X *ᵥ x) • x)
  have he : ip x (X *ᵥ y) = ip y (X *ᵥ x) := by rw [ip_adj', hs, ip_sym]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, ip_sub_l, ip_sub_r,
    ip_smul_l, ip_smul_r, he] at h
  apply le_of_mul_le_mul_left _ hx
  linarith only [h]

/-- Exact polynomial slack for the particular tilted vector used below. -/
lemma tilted {x y : ι → ℂ} {t c v : ℝ} (hx : BridgeJoin.sq x = 1) (hc : c ^ 2 = 1-v)
    (ht : t ^ 2 = ip x y) (hn : 0 ≤ t) (hcn : 0 ≤ c)
    (hy : BridgeJoin.sq y ≤ 2 * t^2 - c^2) :
    BridgeJoin.sq (t • x - c • y) ≤ v * t^2 := by
  rw [sq_sub, sq_scale, sq_scale, hx, ip_smul_l, ip_smul_r, ← ht]
  calc
    _ ≤ t^2 * 1 + c^2 * (2 * t^2 - c^2) - 2 * (t * (c * t^2)) := by
      exact sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left hy (sq_nonneg _)) _) le_rfl
    _ = v * t^2 - c * (2*t+c) * (t-c)^2 := by rw [show v = 1 - c^2 by linarith only [hc]]; ring
    _ ≤ _ := sub_le_self _ (by positivity)

variable [DecidableEq ι]

theorem difference_nn {B : Op ι} (hb : Small B 1) (y : ι → ℂ) :
    0 ≤ ip y ((1 - B) *ᵥ y) := by
  rw [sub_mulVec, one_mulVec, ip_sub_r, ip_self]
  have h := sq_nonnegative (y - B *ᵥ y)
  rw [sq_sub] at h
  linarith only [h, hb y]

/-- Pair the tilted unit vector with any reference vector. -/
theorem unit_tilt {B : Op ι} (hs : Bᴴ = B) (hb : Small B 1)
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) (x η : ι → ℂ)
    (hx : BridgeJoin.sq x = 1) (hk : BridgeJoin.sq (B *ᵥ x) ≤ v) :
    ip η x ≤ Real.sqrt v * Real.sqrt (BridgeJoin.sq η) +
      Real.sqrt (1-v) * Real.sqrt (BridgeJoin.sq η - ip η (B *ᵥ η)) := by
  let X := 1 - B
  let c := Real.sqrt (1-v)
  let t := Real.sqrt (ip x (X *ᵥ x))
  have hxs : Xᴴ = X := by simp [X, hs]
  have hx0 (z) : 0 ≤ ip z (X *ᵥ z) := difference_nn hb z
  have hdef (z) : ip z (X *ᵥ z) = BridgeJoin.sq z - ip z (B *ᵥ z) := by
    rw [show X = 1 - B from rfl, sub_mulVec, one_mulVec, ip_sub_r, ip_self]
  have hy : BridgeJoin.sq (X *ᵥ x) = 1 + BridgeJoin.sq (B *ᵥ x) - 2 * ip x (B *ᵥ x) := by
    rw [show X = 1 - B from rfl, sub_mulVec, one_mulVec, sq_sub, hx]
  have hp : 0 < ip x (X *ᵥ x) := by
    rw [hdef, hx]
    linarith only [sq_nonnegative (X *ᵥ x), hy, hk, hv1]
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have ht2 : t^2 = ip x (X *ᵥ x) := Real.sq_sqrt hp.le
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c^2 = 1-v := Real.sq_sqrt (sub_nonneg.mpr hv1.le)
  have hyb : BridgeJoin.sq (X *ᵥ x) ≤ 2*t^2 - c^2 := by
    rw [ht2, hc2, hdef, hx]
    linarith only [hy, hk]
  have hu : ip η (X *ᵥ x) ≤ t * Real.sqrt (ip η (X *ᵥ η)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, ht2, Real.sq_sqrt (hx0 η)]
    exact form_cauchy hxs hx0 x η hp
  have hvect := tilted hx hc2 ht2 ht.le hc hyb
  have hw : ip η (t • x - c • (X *ᵥ x)) ≤ Real.sqrt v * Real.sqrt (BridgeJoin.sq η) * t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (sq_nonnegative η)]
    refine (cauchy _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left hvect (sq_nonnegative η)).trans (le_of_eq (by ring))
  rw [ip_sub_r, ip_smul_r, ip_smul_r] at hw
  rw [← hdef]
  change ip η x ≤ _ + c * _
  apply le_of_mul_le_mul_left _ ht
  linarith only [hw, mul_le_mul_of_nonneg_left hu hc]

/-- The bilateral lemma in self-adjoint block form. -/
theorem projection_bound {B J : Op ι} (hs : Bᴴ = B) (hb : Small B 1)
    (hj : Jᴴ = J) (he : J * J = J) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1)
    (hk : Small (B * J) v) (η : ι → ℂ) :
    Real.sqrt (BridgeJoin.sq (J *ᵥ η)) ≤ Real.sqrt v * Real.sqrt (BridgeJoin.sq η) +
      Real.sqrt (1-v) * Real.sqrt (BridgeJoin.sq η - ip η (B *ᵥ η)) := by
  rcases (sq_nonnegative (J *ᵥ η)).eq_or_lt with hz | hp
  · rw [← hz, Real.sqrt_zero]
    positivity
  let d := Real.sqrt (BridgeJoin.sq (J *ᵥ η))
  let x := d⁻¹ • (J *ᵥ η)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  have hd2 : d^2 = BridgeJoin.sq (J *ᵥ η) := Real.sq_sqrt hp.le
  have hx : BridgeJoin.sq x = 1 := by
    unfold x
    rw [sq_scale, ← hd2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hd.ne')]
  have hxj : J *ᵥ x = x := by simp only [x, Matrix.mulVec_smul, mulVec_mulVec, he]
  have hbx := hk x
  rw [← mulVec_mulVec, hxj, hx, mul_one] at hbx
  have hpair : ip η x = d := by
    have h : ip η (J *ᵥ η) = BridgeJoin.sq (J *ᵥ η) := by
      rw [sq_gram, gram, hj, he]
    unfold x
    rw [ip_smul_r, h, ← hd2, pow_two, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  exact hpair.symm.le.trans (unit_tilt hs hb hv hv1 x η hx hbx)

#print axioms unit_tilt
#print axioms projection_bound
end MIPStar.Connes.Dinur.BridgeWalsh
