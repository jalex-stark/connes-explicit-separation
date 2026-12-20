import Connes.GapFormal.RimFlat

/-! costpacked.tex. Both union bounds by comparing exponents symbolically. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
variable (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^176947200)

include q m
omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound for simultaneous independence by comparing powers (sec:packed). -/
lemma independence_fee :
    (296*296:ℝ)*((Fintype.card F:ℝ)^175531622*(Fintype.card V:ℝ)⁻¹) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,← pow_mul,← pow_mul,← mul_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    (by norm_num : (296*296:ℝ)*16 ≤ 2^21) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound on all nonzero dual frequencies by comparing powers (sec:packed). -/
lemma frequency_fee :
    (Fintype.card V:ℝ)*(2^476237004*((Fintype.card F:ℝ)⁻¹)^204781911) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,inv_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    show (16:ℝ)=2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

#print axioms independence_fee
#print axioms frequency_fee
end MIPStar.GapFormal.ScalePrice.Incidence
