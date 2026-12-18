module

public import Connes.HingePath

@[expose] public section
/-! HINGE §1. A uniform endpoint estimate from the second three
quarters of an inhomogeneous path. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Heat Accel Weighted Finset
variable {d h n : ℕ} [NeZero d] [NeZero h]
  {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {f : ℕ → ℝ}

theorem decay (hn : n = 2^16) : (1-1/200:ℝ)^n ≤ tiny 430 := by
  have e : Real.exp (-(3/4)) ≤ 1/2 := by
    have t : (9/8:ℝ) ≤ Real.exp (1/8) := by
      linarith only [Real.add_one_le_exp (1/8)]
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) t 6
    rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at v
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ (9/8)^6).trans v)
  have hb : (1-1/200:ℝ) ≤ Real.exp (-(1/200)) := by
    linarith only [Real.add_one_le_exp (-(1/200:ℝ))]
  apply (pow_le_pow_left₀ (by norm_num) hb n).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e 430)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,hn]
  norm_num

theorem root (hn : n = 2^18) (g : Fees U X n f) {q : ℝ} (hq : 0 ≤ q)
    (hx : tiny 430 * cost U X ≤ q^2)
    (hb : ∑ i ∈ range n, (f i)^2 ≤ 2^18*q^2) :
    Real.sqrt (cost U (heat U n X)) ≤ 17*q := by
  have u := (g.sums (2^16)).1
  have l := (mul_le_mul_of_nonneg_right (decay rfl) (cost_pos U X)).trans hx
  rw [min_eq_right (by omega : 2^16 ≤ n),show n-2^16=196608 by omega,Nat.cast_ofNat] at u
  generalize (1 - 1 / 200 : ℝ)^(2^16:ℕ) = c at u l
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [u,l,hb,sq_nonneg q]⟩

structure Contract (U : Fin h → UnitaryMatrix d) (n : ℕ) (q : ℝ) (X : CMatrix d) : Prop where
  travel : length U n X ≤ 15*Real.sqrt (cost U X) + 10240*q
  close : Real.sqrt (cost U (heat U n X)) ≤ 17*q

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem contract {m : ℕ} {a : ℝ} (hn : n = 2^18) (hm : m ≤ 214) (B : Base d)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Accel.Gap U (512*Real.sqrt (score B Y)) Y)
    (hf : ∑ i : Fin (n+1), scoreAt B (heat U i.val X) ≤ (budget m a)^2) :
    Contract U n (budget m a) X := by
  let f (i : ℕ) := 512 * Real.sqrt (scoreAt B (heat U i X))
  have p (i : ℕ) := (Weighted.sound_heat U i).pos hp
  have hs (i : ℕ) : 0 ≤ scoreAt B (heat U i X) := score_pos B (p i)
  have l : Fees U X n f := fun i _ =>
    ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _),h (p i) ((Weighted.sound_heat U i).le_one hu)⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => scoreAt B (heat U i X)),sum_range_succ] at hf
  have ht : ∑ i ∈ range n, scoreAt B (heat U i X) ≤ (budget m a)^2 :=
    (le_add_of_nonneg_right (hs n)).trans hf
  have b : ∑ i ∈ range n, (f i)^2 ≤ 2^18*(budget m a)^2 := by
    have eq (i : ℕ) : (f i)^2 = 512^2 * scoreAt B (heat U i X) := by
      unfold f
      rw [mul_pow,Real.sq_sqrt (hs i)]
    simp only [eq,← mul_sum]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
  refine ⟨short hn l (budget_nonneg _ ha) b,root hn l (budget_nonneg _ ha) ?_ b⟩
  have h0 : cost U X ≤ (2*a)^2 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
  apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
  rw [budget_sq,show tiny 430 * (2*a)^2 = 2^2 * budget 430 (a^2) by rw [budget]; ring]
  exact budget_shift (sq_nonneg _) (by omega)

#print axioms root
#print axioms contract
end MIPStar.Connes.Hinge
