module

public import Connes.FineCut.Second

/-! Coverage after both cuts. The second cut costs at most half a
radius of positive trace mass. The original D increments are the
reference family throughout. -/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} [NeZero d]
variable {a : History U n} {c : Channel U beta} {b : First a c}

omit [NeZero d] in
private theorem sum_cross (f g : Fin n → ℝ) (h0 : ∀ i, 0 ≤ f i) {A B : ℝ}
    (ha : (∑ i, f i) ≤ A) (hb : (∑ i, g i ^ 2) ≤ B) :
    (∑ i, 2 * Real.sqrt (f i) * g i) ≤ 2 * Real.sqrt A * Real.sqrt B := by
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_
    (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  simpa only [Real.sq_sqrt (h0 _)] using Real.sqrt_le_sqrt ha

theorem First.loss (b : First a c) :
    (∑ i, (normalizedTrace (a.D i - b.R i)⁺).re) ≤
    2 * rad * (8/3) + 2 * Real.sqrt (8/3) * Real.sqrt (2 * varBound / width) := by
  let g := fun i => hsNorm ((1 - b.R i) * cap (a.D i) (2 * rad))
  have hh : (∑ i, g i ^ 2) ≤ 2 * varBound / width := by
    apply (le_div_iff₀ width_pos).mpr
    rw [mul_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ =>
      c.cap_loss (a.positive i) (2 * rad) b.interval.2).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (variance_first a c) (by norm_num)
  refine (Finset.sum_le_sum fun i _ => capped_trace (a.positive i) (a.D_le i) first_level.le
    (a.proj i) (a.D_rank i) (b.proj i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left a.mass first_level.le)
    (sum_cross _ g (fun i => (Complex.nonneg_iff.mp
      (normalizedTrace_nonneg _ (a.proj i).nonneg)).1) a.mass hh)

namespace Second

variable (e : Second b)

omit [NeZero d] in
theorem miss (i : Fin n) :
    margin * hsNorm ((1 - e.Q i) * b.R i)^2 ≤ c.variance (b.R i) := by
  have hi := normalizedTrace_mul_re_mono (b.proj i).nonneg
    (missed (c.symm_pos (b.proj i).nonneg) (c.symm_le_one (b.proj i).le_one) e.interval.2)
  rw [mul_smul_comm,normalizedTrace_real_smul,
    SmoothCover.projection_product_trace (e.proj i).one_sub (b.proj i),
    mul_sub,mul_one,normalizedTrace_sub,Complex.sub_re] at hi
  rwa [Channel.variance,(b.proj i).isIdempotentElem.eq]

theorem loss : (∑ i, (normalizedTrace (b.R i - e.Q i)⁺).re) ≤ rad/2 := by
  let g := fun i => hsNorm ((1 - e.Q i) * b.R i)
  have hh : (∑ i, g i ^ 2) ≤ motion / margin := by
    apply (le_div_iff₀ margin_pos).mpr
    rw [mul_comm,Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => e.miss i).trans b.variance
  refine (Finset.sum_le_sum fun i _ =>
    one_sided_trace (b.proj i).nonneg (b.proj i).le_one (e.proj i) (b.proj i)
      (b.proj i).isIdempotentElem.eq).trans ?_
  refine (sum_cross _ g (fun i => (Complex.nonneg_iff.mp
    (normalizedTrace_nonneg _ (b.proj i).nonneg)).1) b.total hh).trans ?_
  have ha : Real.sqrt (11/4) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb : Real.sqrt (motion / margin) ≤ rad / 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num [rad],by norm_num [rad,motion,margin]⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (Real.sqrt_nonneg _)
    (by norm_num)).trans (by linarith)

private theorem arithmetic :
    2 * rad + ((2*rad*(8/3) + 2 * Real.sqrt (8/3) * Real.sqrt (2*varBound/width) + rad/2)
      + budget) ≤ 9*rad := by
  have h1 : Real.sqrt (8 / 3) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (2 * varBound / width) ≤ (1/2)^61 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num [varBound, width]⟩
  have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  unfold rad budget
  linarith only [h3]

theorem coverage (P : Fin n → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hle : ∀ i, P i ≤ e.Q i)
    (hcost : (∑ i, (normalizedTrace (e.Q i - P i)).re) ≤ budget) :
    (normalizedTrace (1 - ∑ i, P i : CMatrix d)⁺).re ≤ 9 * rad := by
  have he := Cover.positive_trace_comparison a.D P (fun i => (a.positive i).isSelfAdjoint)
    hp a.D_sum
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    SmoothCover.rounded_trim_trace (a.positive i) (e.proj i) (hp i) (hle i)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    normalizedTrace_posPart_add_le
      ((a.positive i).isSelfAdjoint.sub (b.proj i).isSelfAdjoint)
      ((b.proj i).isSelfAdjoint.sub (e.proj i).isSelfAdjoint)
  simp only [sub_add_sub_cancel, Finset.sum_add_distrib] at hh ht
  exact he.trans ((add_le_add a.missing (ht.trans
    (add_le_add (hh.trans (add_le_add b.loss e.loss)) hcost))).trans arithmetic)

end Second
end MIPStar.Connes.FineCut
