module

public import Connes.Weighted.Block

@[expose] public section
/-! Use 2²² heat steps. The exponential estimate is obtained from
(1+1/8)⁶ ≥ 2. The number of weak-gap tests and their path lengths
are both reduced by this shorter heat time. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown
variable {d h n m : ℕ} {a : ℝ}

theorem short_decay :
    (1 - (1/512 : ℝ))^(2^22 : ℕ) ≤ tiny 10840 := by
  have e : Real.exp (-(3/4)) ≤ 1/2 := by
    have t : (9/8:ℝ) ≤ Real.exp (1/8) := by
      linarith only [Real.add_one_le_exp (1/8)]
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) t 6
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at v
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ (9/8)^6).trans v)
  have hb : (1:ℝ) - 1/512 ≤ Real.exp (-(1/512)) := by
    linarith only [Real.add_one_le_exp (-(1/512:ℝ))]
  apply (pow_le_pow_left₀ (by norm_num) hb _).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e 10840)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  norm_num

theorem local_error (m : ℕ) (ha : 0 ≤ a) :
    (512 * budget (m+143) a)^2 ≤ (budget (m+134) a)^2 :=
  pow_le_pow_left₀ (mul_nonneg (by norm_num) (budget_nonneg _ ha))
    (budget_scale (m:=9) ha (by norm_num) (by omega)) _

theorem Tested.shortT {B : Base d} {X : CMatrix d}
    (h : Tested B X (budget (m+143) a)) (ha : 0 ≤ a) (hx : IsSelfAdjoint X) :
    AtGap B.shears X ((budget (m+134) a)^2) :=
  (shear_pointwise B.shears hx (budget_nonneg _ ha) h.shear).trans
    (add_le_add_right (local_error _ ha) _)

theorem Tested.shortH [NeZero d] {B : Base d} {X : CMatrix d}
    (h : Tested B X (budget (m+143) a)) (ha : 0 ≤ a) (hx : IsSelfAdjoint X) :
    AtGap B.powers X ((budget (m+134) a)^2) := by
  have hp := FiveSharp.pointwise B X (h.shift_bound hx)
  unfold AtGap
  linarith only [hp, matrixCoordinateEnergy_nonneg B.powers X, local_error m ha,
    sq_nonneg (budget (m+143) a)]

theorem short_path [NeZero d] [NeZero h] (hn : n = 2^22) (hm : m ≤ 5000)
    (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a)
    (hp : ∀ i < n, AtGap U (heat U i X) ((budget (m+134) a)^2)) :
    AtHeat U n (budget (m+112) a) X := by
  subst n
  obtain ⟨he,hd⟩ := heat_path U X (sq_nonneg _) _ hp
  unfold AtHeat
  rw [cost_egy,cost_egy]
  constructor
  · refine hd.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num)
    · rw [Real.sqrt_sq (budget_nonneg _ ha), Nat.cast_pow, Nat.cast_ofNat]
      exact budget_shift ha (by omega)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨budget_nonneg _ ha,he.trans ?_⟩
    have h0 := (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      (pow_le_pow_left₀ (hsNorm_nonneg X) hx 2)
    have h1 := mul_le_mul short_decay h0 (matrixCoordinateEnergy_nonneg U X) (tiny_pos _).le
    rw [budget_sq,budget_sq]
    apply le_trans (add_le_add h1 le_rfl)
    rw [show tiny 10840 * (2*a)^2 = 2^2 * budget 10840 (a^2) by rw [budget]; ring]
    let t := (m+112)*2
    exact (add_le_add (budget_shift (k:=t+1) (sq_nonneg a) (by unfold t; omega))
      (budget_scale (k:=t+1) (m:=9) (sq_nonneg a) (by norm_num) (by unfold t; omega))).trans_eq
        (budget_double t _)

#print axioms short_path
end MIPStar.Connes.Weighted
