import Connes.Phase3Obstruction.BriskFees
import Deprecated.Connes.Phase3Obstruction.SharpPace

/-! Specialize the weighted two-step estimate to the shear channel. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk.Shear
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {d n h m : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X : CMatrix d} {a q : ℝ}
theorem decay332 (hn : n = 25100) : (1-2/201:ℝ)^n ≤ tiny 332 := by
  have e : Real.exp (-(3/4)) ≤ 1/2 := by
    have t : (9/8:ℝ) ≤ Real.exp (1/8) := by
      linarith only [Real.add_one_le_exp (1/8)]
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) t 6
    rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at v
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ (9/8)^6).trans v)
  have hb : (1-2/201:ℝ) ≤ Real.exp (-(2/201)) := by
    linarith only [Real.add_one_le_exp (-(2/201:ℝ))]
  apply (pow_le_pow_left₀ (by norm_num) hb n).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e 332)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,hn]
  norm_num

structure Pace (U : Fin h → UnitaryMatrix d) (n : ℕ) (q : ℝ) (X : CMatrix d) : Prop where
  travel : length U n X ^ 2 ≤ 202*cost U X + 104857600*q^2
  close : Real.sqrt (cost U (heat U n X)) ≤ 46*q

theorem shortPace {f : ℕ → ℝ} (hn : n = 50000) (g : Accel.Fees U X (n+1) f) (hq : 0 ≤ q)
    (hx : tiny 332 * cost U X ≤ q^2)
    (hb : ∑ i ∈ range (n+1), (f i)^2 ≤ 2^18*q^2) :
    Pace U n q X := by
  constructor
  · let j := n/2 - 1
    have w : n = (j+1)+(j+1) := by unfold j; omega
    have e : j+1 ≤ n+1 := by omega
    have u := Hinge.spent (j:=j) (f:=f) (U:=U) (X:=X) fun i hi => g i (by omega)
    have t := (sum_le_sum_of_subset_of_nonneg (range_mono e)
      (fun i _ _ => sq_nonneg (f i))).trans hb
    rw [w,twice]
    dsimp only at u
    linarith only [u,t,cost_pos U (heat U (j+1) X),
      sq_nonneg (hsNorm (heat U (j+1) X - matrixLazyMarkov U (heat U (j+1) X)))]
  · have u := rapid (g:=200) (ρ:=1-2/201) (n:=n) (X:=X) (U:=U) (f:=f)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun i hi => (g i (by omega)).2) 25100
    have l := (mul_le_mul_of_nonneg_right (decay332 rfl) (cost_pos U X)).trans hx
    rw [min_eq_right (by omega : 25100 ≤ n),show n-25100=24900 by omega,Nat.cast_ofNat] at u
    generalize (1 - 2 / 201 : ℝ)^(25100:ℕ) = c at u l
    rw [sum_range_succ] at hb
    exact Real.sqrt_le_iff.mpr ⟨by positivity,
      by linarith only [u,l,hb,sq_nonneg q,sq_nonneg (f n)]⟩

theorem payPace {m : ℕ} {a : ℝ} (hn : n = 50000) (hm : m ≤ 165) (J : Charge d) (hJ : ∀ {X}, 0 ≤ X → 0 ≤ J X)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Accel.Gap U (512*Real.sqrt (J Y)) Y)
    (hf : ∑ i : Fin (n+1), evaluate J (heat U i.val X) ≤ (budget m a)^2) :
    Pace U n (budget m a) X := by
  let f (i : ℕ) := 512 * Real.sqrt (evaluate J (heat U i X))
  have p (i : ℕ) := (Weighted.sound_heat U i).pos hp
  have hs (i : ℕ) : 0 ≤ evaluate J (heat U i X) := hJ (p i)
  have l : Accel.Fees U X (n+1) f := fun i _ =>
    ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),h (p i) ((Weighted.sound_heat U i).le_one hu)⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => evaluate J (heat U i X))] at hf
  have b : ∑ i ∈ range (n+1), (f i)^2 ≤ 2^18*(budget m a)^2 := by
    have eq (i : ℕ) : (f i)^2 = 512^2 * evaluate J (heat U i X) := by
      unfold f
      rw [mul_pow,Real.sq_sqrt (hs i)]
    simp only [eq,← mul_sum]
    exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)
  refine shortPace hn l (budget_nonneg _ ha) ?_ b
  have h0 : cost U X ≤ (2*a)^2 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
  apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
  rw [budget_sq,show tiny 332 * (2*a)^2 = 2^2 * budget 332 (a^2) by rw [Weighted.budget]; ring]
  exact budget_shift (sq_nonneg _) (by omega)

theorem payMultiple (hn : n = 50000) (hm : m ≤ 165) (J : Charge d)
    (hJ : ∀ {X}, 0 ≤ X → 0 ≤ J X)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Accel.Gap U (512*Real.sqrt (J Y)) Y)
    {c : ℝ} (hc : 1 ≤ c)
    (hf : ∑ i : Fin (n+1), evaluate J (heat U i.val X) ≤ (c*budget m a)^2) :
    Pace U n (c*budget m a) X := by
  rw [show c * budget m a = budget m (c*a) by exact mul_left_comm _ _ _] at hf ⊢
  exact payPace hn hm J hJ (mul_nonneg (by linarith) ha)
    (hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha hc) (by norm_num))) hp hu h hf

end MIPStar.Connes.Phase3Obstruction.Brisk.Shear
