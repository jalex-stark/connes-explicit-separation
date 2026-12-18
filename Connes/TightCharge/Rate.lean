module

public import Connes.SixRepair.Rate

@[expose] public section
/-! Four corrections with a factor 20 recurrence. -/
namespace MIPStar.Connes.TightCharge

noncomputable def rate : ℕ → ℝ
  | 0 => 20^15
  | 1 => 20^7
  | 2 => 20^3
  | 3 => 20
  | _ => 1

theorem rate_nonneg (j : ℕ) : 0 ≤ rate j := by
  by_cases h : j ≤ 3
  · interval_cases j <;> norm_num [rate]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
  rw [hk, Nat.add_comm]
  exact zero_le_one

theorem rate_step (j : ℕ) (hj : j < 4) :
    rate j / 20 ≤ rate (j+1)^2 := by
  interval_cases j <;> norm_num [rate]

variable {t e e' z x : ℝ}

theorem rate_energy (j : ℕ) (hj : j < 4) (ht : 0 ≤ t)
    (he : e ≤ rate j*t) (he' : e'^2 ≤ e*t/20) :
    (e' ≤ t ∨ e' ≤ e / 16) ∧ e' ≤ rate (j+1)*t := by
  constructor
  · by_cases h : e' ≤ t
    · exact Or.inl h
    right
    have hp := ht.trans_lt (not_le.mp h)
    apply le_of_mul_le_mul_left _ hp
    by_cases he₀ : 0 ≤ e
    · linarith only [he',mul_le_mul_of_nonneg_left (not_le.mp h).le he₀,mul_nonneg he₀ ht]
    linarith only [he',mul_nonpos_of_nonpos_of_nonneg (not_le.mp he₀).le ht,sq_pos_of_pos hp]
  · refine (Real.le_sqrt_of_sq_le he').trans ?_
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (rate_nonneg _) ht, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right (rate_step j hj) (sq_nonneg t),
      mul_le_mul_of_nonneg_right he ht]

end MIPStar.Connes.TightCharge
