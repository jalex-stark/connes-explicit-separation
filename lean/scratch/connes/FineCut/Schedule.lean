module

public import scratch.connes.FineCut.Exclusion

/-! The five coarea iterations. Energy is bounded both by a fixed
geometric contraction and by an improving dyadic schedule. -/

@[expose] public section
namespace MIPStar.Connes.FineCut

open Refine

set_option exponentiation.threshold 2048

noncomputable def rate : ℕ → ℝ
  | 0 => (1/2)^26
  | 1 => (1/2)^191
  | 2 => (1/2)^273
  | 3 => (1/2)^314
  | 4 => (1/2)^335
  | _ => accuracy

theorem rate_nonneg (j : ℕ) : 0 ≤ rate j := by
  by_cases h : j ≤ 4
  · interval_cases j <;> norm_num [rate]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
  rw [hk, Nat.add_comm]
  exact accuracy_pos.le

theorem rate_step (j : ℕ) (hj : j < 5) :
    2^28 * sigma * rate j ≤ rate (j+1)^2 := by
  interval_cases j <;> norm_num [sigma,rate,accuracy]

theorem rate_last : rate 5 = accuracy := rfl

variable {t e e' z x : ℝ}

theorem rate_energy (j : ℕ) (hj : j < 5) (ht : 0 ≤ t)
    (h : accuracy*t ≤ e) (he : e ≤ rate j*t)
    (he' : e'^2 ≤ 2^28*sigma*e*t) :
    e' ≤ e / 64 ∧ e' ≤ rate (j+1)*t := by
  have h₀ := (mul_nonneg accuracy_pos.le ht).trans h
  have hσ := sigma_pos
  constructor
  · apply le_trans (Real.le_sqrt_of_sq_le he')
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hi : 2^28*sigma ≤ accuracy / 4096 := by norm_num [sigma,accuracy]
    have he₁ := mul_le_mul_of_nonneg_right hi (mul_nonneg h₀ ht)
    linarith only [he₁, mul_le_mul_of_nonneg_left h h₀]
  · apply le_trans (Real.le_sqrt_of_sq_le he')
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (rate_nonneg _) ht, ?_⟩
    have hi := mul_le_mul_of_nonneg_right (rate_step j hj) (sq_nonneg t)
    linarith only [hi,mul_le_mul_of_nonneg_left he
      (show 0 ≤ 2^28*sigma*t by positivity)]

theorem improve_once (ht : 0 ≤ t) (h : accuracy*t ≤ e)
    (hz : 0 ≤ z) (hz' : z ≤ sigma*t)
    (hx : x ≤ 2*1024^2*e + sigma*t) (he' : 0 ≤ e')
    (hc : e' ≤ 9*Real.sqrt ((2*z+x)*z)) (hxx : 0 ≤ x) :
    9*x ≤ (5*1024)^2*e ∧ e'^2 ≤ 2^28*sigma*e*t := by
  have hs : sigma*t ≤ e :=
    (mul_le_mul_of_nonneg_right (by norm_num [sigma,accuracy] : sigma ≤ accuracy) ht).trans h
  have h₀ := (mul_nonneg accuracy_pos.le ht).trans h
  constructor
  · linarith only [hx,hs,h₀]
  have hg := pow_le_pow_left₀ he' hc 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hg
  have hi : 9^2*(2*z+x) ≤ 2^28*e := by linarith only [hx,hz',hs,h₀]
  linarith only [hg,mul_le_mul hi hz' hz (by positivity)]

theorem sum_distance (he : 0 ≤ e) (_he₁ : 0 ≤ e') (hb : e' ≤ e / 64)
    (hx : x^2 ≤ (5*1024)^2 * e) (hz : z^2 ≤ (6*1024)^2 * e') :
    z+x ≤ 6*1024*Real.sqrt e := by
  have hsq := Real.sq_sqrt he
  have ha : x ≤ 5*1024*Real.sqrt e :=
    (Real.le_sqrt_of_sq_le hx).trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hsq]⟩)
  have hb' : z ≤ 1024*Real.sqrt e :=
    (Real.le_sqrt_of_sq_le hz).trans (Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith only [hsq,hb,_he₁]⟩)
  linarith only [ha,hb']

end MIPStar.Connes.FineCut
