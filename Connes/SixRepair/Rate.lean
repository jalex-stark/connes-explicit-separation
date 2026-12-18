module

public import Connes.FineCut.Coarea

/-!
# Adaptive contraction

The original five-step proof used a fixed 1/64 geometric contraction
even on the last correction. Here we stop as soon as the goal is
attained. If a correction did not attain it, then its energy contracted
at least sixteenfold. This allows a larger local image error.
-/

@[expose] public section
namespace MIPStar.Connes.SixRepair

noncomputable def rate : ℕ → ℝ
  | 0 => 2^188
  | 1 => 2^92
  | 2 => 2^44
  | 3 => 2^20
  | 4 => 2^8
  | 5 => 2^2
  | _ => 1

theorem rate_nonneg (j : ℕ) : 0 ≤ rate j := by
  by_cases h : j ≤ 5
  · interval_cases j <;> norm_num [rate]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 6 ≤ j by omega)
  rw [hk, Nat.add_comm]
  exact zero_le_one

theorem rate_step (j : ℕ) (hj : j < 6) :
    rate j / 16 ≤ rate (j+1)^2 := by
  interval_cases j <;> norm_num [rate]

variable {t e e' z x : ℝ}

theorem rate_energy (j : ℕ) (hj : j < 6) (ht : 0 ≤ t)
    (he : e ≤ rate j*t) (he' : e'^2 ≤ e*t/16) :
    (e' ≤ t ∨ e' ≤ e / 16) ∧ e' ≤ rate (j+1)*t := by
  constructor
  · by_cases h : e' ≤ t
    · exact Or.inl h
    right
    have hp := ht.trans_lt (not_le.mp h)
    apply le_of_mul_le_mul_left _ hp
    by_cases he₀ : 0 ≤ e
    · linarith only [he',mul_le_mul_of_nonneg_left (not_le.mp h).le he₀]
    linarith only [he',mul_nonpos_of_nonpos_of_nonneg (not_le.mp he₀).le ht,sq_pos_of_pos hp]
  · refine (Real.le_sqrt_of_sq_le he').trans ?_
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (rate_nonneg _) ht, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (rate_step j hj) (sq_nonneg t),
      mul_le_mul_of_nonneg_right he ht]

theorem improve_once (ht : 0 ≤ t) (h : t ≤ e)
    (hz : 0 ≤ z) (hz' : z ≤ (1/2)^32*t)
    (hx : x ≤ 2*1024^2*e + t) (he' : 0 ≤ e')
    (hc : e' ≤ 9*Real.sqrt ((2*z+x)*z)) (hxx : 0 ≤ x) :
    9*x ≤ (9/2*1024)^2*e ∧ e'^2 ≤ e*t/16 := by
  have he := ht.trans h
  constructor
  · linarith only [hx,h,he]
  have hg := pow_le_pow_left₀ he' hc 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hg
  have hi : 9^2*(2*z+x) ≤ 2^28*e := by linarith only [hx,hz',h,ht]
  linarith only [hg,mul_le_mul hi hz' hz (by positivity)]

theorem sum_distance (he : 0 ≤ e) (hb : e' ≤ e / 16)
    (hx : x^2 ≤ (9/2*1024)^2 * e) (hz : z^2 ≤ (6*1024)^2 * e') :
    z+x ≤ 6*1024*Real.sqrt e := by
  have hsq := Real.sq_sqrt he
  have ha : x ≤ 9/2*1024*Real.sqrt e :=
    (Real.le_sqrt_of_sq_le hx).trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hsq]⟩)
  have hb' : z ≤ 3/2*1024*Real.sqrt e :=
    (Real.le_sqrt_of_sq_le hz).trans (Real.sqrt_le_iff.mpr
      ⟨by positivity,by nlinarith only [hsq,hb]⟩)
  linarith only [ha,hb']

end MIPStar.Connes.SixRepair
