module

public import Connes.RootSOS.HeatScalar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! FINITE2 §2. A logarithmic number of steps is enough for both the error
in the telescoping distance bound and the final root energy. -/

namespace MIPStar.Connes.RootSOS

variable {β lam ε : ℝ}

/-- Lower bound on the iteration count, independent of the matrix size. -/
theorem heatSteps_lower (β : ℝ) : 4096 * Real.log (β⁻¹) ≤ (heatSteps β : ℝ) :=
  Nat.le_ceil _

theorem heatSteps_upper (hβ : 0 < β) (hu : β ≤ 1) :
    (heatSteps β : ℝ) ≤ 4096 * β⁻¹ + 1 := by
  have hlog := Real.log_nonneg ((one_le_inv₀ hβ).mpr hu)
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 4096 * Real.log (β⁻¹) by positivity)
  exact ceil.le.trans (by linarith only [Real.log_le_self (inv_nonneg.mpr hβ.le)])

/-- Additive error accumulated by the individual heat steps. -/
theorem heatSteps_distance (hβ : 0 < β) (hsmall : β ≤ (2^100 : ℝ)⁻¹)
    (htiny : ε ≤ β^16) : (heatSteps β : ℝ) * Real.sqrt ε ≤ heatError β := by
  have hu : β ≤ 1 := hsmall.trans (by norm_num)
  have he : Real.sqrt ε ≤ β^8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact htiny⟩
  have c : 4097 * β ≤ 1 / (2^20:ℝ)^2 := by linarith only [hsmall]
  calc
    _ ≤ (4096*β⁻¹ + 1) * β^8 :=
      mul_le_mul (heatSteps_upper hβ hu) he (Real.sqrt_nonneg _) (by positivity)
    _ = 4096 * β^7 + β^8 := by field_simp
    _ ≤ 4097 * β^3 := by
      linarith only [pow_le_pow_of_le_one hβ.le hu (show 3 ≤ 7 by decide),
        pow_le_pow_of_le_one hβ.le hu (show 3 ≤ 8 by decide)]
    _ = 4097 * β * β^2 := by ring
    _ ≤ (1 / (2^20:ℝ)^2) * β^2 := mul_le_mul_of_nonneg_right c (sq_nonneg _)
    _ = heatError β := by unfold heatError; ring

/-- Pure geometric decay at the prescribed iteration count. -/
theorem heatSteps_exp (hlam : 1/512 ≤ lam) (hβ : 0 < β) :
    Real.exp (-(heatSteps β : ℝ) * lam) ≤ β^8 := by
  have e := heatSteps_lower β
  rw [Real.log_inv] at e
  have k := mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg (α := ℝ) (heatSteps β))
  have t : -(heatSteps β : ℝ) * lam ≤ (↑(8 : ℕ) : ℝ) * Real.log β := by
    norm_num
    linarith only [e,k]
  exact (Real.exp_le_exp.mpr t).trans_eq (by rw [Real.exp_nat_mul, Real.exp_log hβ])

/-- Residual root energy, including the tolerance of the weak gap. -/
theorem heatSteps_energy (hlam : 1/512 ≤ lam) (hβ : 0 < β)
    (hsmall : β ≤ (2^100 : ℝ)⁻¹) (htiny : ε ≤ β^16) :
    Real.sqrt (Real.exp (-(heatSteps β : ℝ) * lam) + ε / lam) ≤ heatError β := by
  have hu : β ≤ 1 := hsmall.trans (by norm_num)
  have hp : 0 < lam := by linarith
  have he : ε / lam ≤ 512 * β^16 := by
    rw [div_le_iff₀ hp]
    linarith only [htiny, mul_le_mul_of_nonneg_left hlam (pow_nonneg hβ.le 16)]
  have c : 513 * β ≤ 1 / (2^20:ℝ)^4 := by linarith only [hsmall]
  refine Real.sqrt_le_iff.mpr ⟨sq_nonneg _, ?_⟩
  calc
    _ ≤ β^8 + 512 * β^16 := add_le_add (heatSteps_exp hlam hβ) he
    _ ≤ 513 * β^5 := by
      linarith only [pow_le_pow_of_le_one hβ.le hu (show 5 ≤ 8 by decide),
        pow_le_pow_of_le_one hβ.le hu (show 5 ≤ 16 by decide)]
    _ = 513 * β * β^4 := by ring
    _ ≤ (1 / (2^20:ℝ)^4) * β^4 := mul_le_mul_of_nonneg_right c (by positivity)
    _ = heatError β ^ 2 := by unfold heatError; ring

#print axioms heatSteps_distance
#print axioms heatSteps_energy
end MIPStar.Connes.RootSOS
