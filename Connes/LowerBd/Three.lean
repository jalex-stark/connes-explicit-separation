import Connes.LowerBd.Forms

/-!
# A quantitative obstruction on three rows

The ordered-vector argument gives constants that work before taking the supremum.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The quadratic expression used to test whether a reply can exclude one vector. -/
def test (K : ℝ) (T : H →L[ℂ] H) (v w z : H) : ℝ :=
  2*K*(sq T v + sq T w + sq T z) - (K-1)*sq T (v + w + z)

theorem test_sum {ι : Type*} [Fintype ι] (K : ℝ) (T : ι → H →L[ℂ] H) (v w z : H) :
    ∑ i, test K (T i) v w z = test K (∑ i, T i) v w z := by
  simp only [test, sum_sub_distrib, ← mul_sum, sum_add_distrib, sq_sum]

theorem test_left {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K^2 * sq T v) ≤ test K T v w z := by
  have h := sq_pos ht (v + w + z - (K : ℂ) • v)
  rw [sq_sub ht, sq_smul, bil_smul, bil_symm ht _ v, bil_add, bil_add,
    sq_add ht, sq_add ht, bil_symm ht (v + w) z, bil_add, bil_symm ht z v,
    bil_symm ht z w] at h
  have h' := sq_pos ht (w - z)
  rw [sq_sub ht] at h'
  rw [test, sq_add ht, sq_add ht, bil_symm ht (v + w) z, bil_add, bil_symm ht z v,
    bil_symm ht z w]
  change 0 ≤ _ + K ^ 2 * sq T v - 2 * (K * (sq T v + _ + _)) at h
  linarith only [h, mul_nonneg hk h', mul_nonneg hk (sq_pos ht v)]

theorem test_middle {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K^2 * sq T w) ≤ test K T v w z := by
  simpa only [test, add_comm w v, add_comm (sq T w) (sq T v)]
    using test_left ht hk w v z

theorem test_right {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K^2 * sq T z) ≤ test K T v w z := by
  simpa only [test, add_assoc z v w, add_assoc (sq T z) (sq T v) (sq T w),
    add_comm z (v + w), add_comm (sq T z) (sq T v + sq T w)] using test_left ht hk z v w

variable [CompleteSpace H]
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The last row acts after the middle row in this vector. -/
def liftVec (R : Row C H) (s : ℝ) (c : C) (x : H) : H := x + (s : ℂ) • R.op c x

theorem lift_sum (Q : Row B H) (R : Row C H) (s : ℝ) (c : C) (x : H) :
    ∑ b, liftVec R s c (Q.op b x) = liftVec R s c x := by
  simp only [liftVec, sum_add_distrib, ← smul_sum, ← map_sum, Q.sum_apply]

theorem lift_energy (R : Row C H) (s : ℝ) (x : H) :
    ∑ c, sq 1 (liftVec R s c x) =
    (Fintype.card C + 2*s)*sq 1 x + s^2*(∑ c, sq 1 (R.op c x)) := by
  simp only [liftVec, sq_add positive_one, sq_smul, bil_smul, sum_add_distrib, ← mul_sum,
    bil_sum, R.sum_apply, sum_const, card_univ, nsmul_eq_mul]
  unfold sq
  ring

theorem double_energy (Q : Row B H) (R : Row C H) (s : ℝ) (hs : 0 ≤ s)
    (u : H) (hu : sq 1 u = 1) :
    ∑ c, ∑ b, sq 1 (liftVec R s c (Q.op b u)) ≤ Fintype.card C + 2*s + s^2 := by
  rw [sum_comm]
  calc
    _ ≤ ∑ b, (Fintype.card C + 2*s + s^2)*sq 1 (Q.op b u) := by
      apply sum_le_sum
      intro b _
      rw [lift_energy, add_mul (_ + _) (s^2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (R.energy _) (sq_nonneg s))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) ((Q.energy u).trans hu.le)

theorem sum_sq_shift (v : H) (w : B → H) (hw : ∑ b, w b = v) :
    ∑ b, sq 1 (v + w b) = (Fintype.card B + (2:ℝ))*sq 1 v + ∑ b, sq 1 (w b) := by
  simp only [sq_add positive_one, sum_add_distrib, ← mul_sum, bil_sum, hw, sum_const,
    card_univ, nsmul_eq_mul]
  unfold sq
  ring

/-- The contribution of a fixed last-row answer, summed over the middle row. -/
theorem test_one_row (K : ℝ) (u z : H) (w : B → H) (hw : ∑ b, w b = u + z) :
    ∑ b, test K 1 u (w b) z =
      2*K*Fintype.card B*(sq 1 u + sq 1 z) -
      (K-1)*(Fintype.card B + 2)*sq 1 (u+z) + (K+1)*∑ b, sq 1 (w b) := by
  have h (b : B) : u + w b + z = (u + z) + w b := add_right_comm _ _ _
  simp only [test, h, sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_sq_shift _ w hw,
    sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Total test with the first row already summed out. -/
def totalTest (Q : Row B H) (R : Row C H) (K s : ℝ) (u : H) : ℝ :=
  ∑ c, ∑ b, test K 1 u (liftVec R s c (Q.op b u)) ((s : ℂ) • R.op c u)

theorem test_identity (Q : Row B H) (R : Row C H) (K s : ℝ) (u : H)
    (hu : sq 1 u = 1) :
    totalTest Q R K s u =
      2*K*Fintype.card B*(Fintype.card C + s^2*(∑ c, sq 1 (R.op c u))) -
      (K-1)*(Fintype.card B + 2)*(Fintype.card C + 2*s + s^2*(∑ c, sq 1 (R.op c u))) +
      (K+1)*(∑ c, ∑ b, sq 1 (liftVec R s c (Q.op b u))) := by
  have h (c : C) := test_one_row K u _ _ (lift_sum Q R s c u)
  unfold totalTest
  rw [sum_congr rfl (fun c _ => h c)]
  have hz : ∑ c, sq 1 (u + (s : ℂ) • R.op c u) =
      (Fintype.card C + 2*s)*sq 1 u + s^2*(∑ c, sq 1 (R.op c u)) := lift_energy R s u
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sq_smul, hz, hu, sum_const,
    card_univ, nsmul_eq_mul, mul_one]

theorem linear_in_rows {m M n g K s : ℝ} (hm : m ≤ M) (hk : 1 ≤ K)
    (hn : 2*s ≤ n + s^2*g) (hs : 0 ≤ s) (U : ℝ) :
    2*K*m*(n+s^2*g) - (K-1)*(m+2)*(n + 2*s + s^2*g) + (K+1)*U ≤
      2*K*M*(n+s^2*g) - (K-1)*(M+2)*(n + 2*s + s^2*g) + (K+1)*U := by
  have h : 0 ≤ (K+1)*(n+s^2*g) - (K-1)*(2*s) := by
    linarith only [mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ K+1), hs]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) h]

theorem scalar_row_bound (R : Row C H) (s : ℝ) (u : H) (hu : sq 1 u = 1) :
    2*s ≤ Fintype.card C + s^2*(∑ c, sq 1 (R.op c u)) := by
  have h := Finset.sum_nonneg (s := univ) fun c _ =>
    sq_pos positive_one (u - (s : ℂ) • R.op c u)
  simp only [sq_sub positive_one, sq_smul, bil_smul, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, bil_sum, R.sum_apply, sum_const, card_univ, nsmul_eq_mul] at h
  change 0 ≤ _ + _ - 2 * (s * sq 1 u) at h
  rw [hu] at h
  linarith only [h]

/-- Strict test deficit when the last two rows have at most three answers each. -/
theorem ternary_deficit (Q : Row B H) (R : Row C H) (u : H) (hu : sq 1 u = 1)
    (hm : Fintype.card B ≤ 3) (hn : Fintype.card C ≤ 3) :
    totalTest Q R 66 2 u ≤ -66 := by
  rw [test_identity Q R 66 2 u hu]
  apply (linear_in_rows (M := 3) (by exact_mod_cast hm) (by norm_num)
    (scalar_row_bound R 2 u hu) (by norm_num) _).trans
  have hnc : (Fintype.card C : ℝ) ≤ 3 := by exact_mod_cast hn
  linarith only [hnc, (R.energy u).trans hu.le, double_energy Q R 2 (by norm_num) u hu]

/-- Unequal alphabets are also possible, including two against eight. -/
theorem mixed_deficit (Q : Row B H) (R : Row C H) (u : H) (hu : sq 1 u = 1)
    (hm : Fintype.card B ≤ 2) (hn : Fintype.card C ≤ 8) :
    totalTest Q R 230 3 u ≤ -115 := by
  rw [test_identity Q R 230 3 u hu]
  apply (linear_in_rows (M := 2) (by exact_mod_cast hm) (by norm_num)
    (scalar_row_bound R 3 u hu) (by norm_num) _).trans
  have hnc : (Fintype.card C : ℝ) ≤ 8 := by exact_mod_cast hn
  linarith only [hnc, (R.energy u).trans hu.le, double_energy Q R 3 (by norm_num) u hu]

end
end MIPStar.LowerBd
