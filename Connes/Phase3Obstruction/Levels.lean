import Connes.Phase3Obstruction.Meter

/-! Earlier cycles tolerate larger errors. Doubling the allowance
for every eight remaining cycles gives a summable charge. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 680000
set_option maxRecDepth 12000

def level (k : ℕ) : ℕ := 2^(k/8)

theorem levelOne (k : ℕ) : 1 ≤ level k := by unfold level; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem levelPos (k : ℕ) : 0 < (level k : ℝ) := by
  exact_mod_cast Nat.lt_of_succ_le (levelOne k)

theorem levelMono {j k : ℕ} (h : j ≤ k) : level j ≤ level k :=
  Nat.pow_le_pow_right (by decide) (by omega)

noncomputable def levelFee (k : ℕ) : ℝ := 1/(level k : ℝ)^2

theorem levelBase (k : ℕ) : 0 ≤ levelFee k ∧ levelFee k ≤ 1 := by
  have h : (1:ℝ) ≤ level k := by exact_mod_cast levelOne k
  unfold levelFee
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (one_le_pow₀ h) |>.trans_eq (by norm_num)⟩

theorem levelNext (k : ℕ) : levelFee (8+k) = 1/4 * levelFee k := by
  rw [levelFee,levelFee,level,level,show (8+k)/8 = k/8+1 by omega,pow_succ (2:ℕ),Nat.cast_mul,
    Nat.cast_ofNat,mul_pow]
  ring

theorem levelBound (k : ℕ) : ∑ j ∈ range k, levelFee j ≤ 32/3 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have b (t : ℕ) : ∑ j ∈ range t, levelFee j ≤ (t:ℝ) := by
      apply (sum_le_sum (s:=range t) fun j _ => (levelBase j).2).trans_eq
      simp
    by_cases h : k ≤ 8
    · exact (b k).trans ((Nat.cast_le.mpr h).trans (by norm_num))
    have ht := ih (k-8) (by omega)
    rw [show k = 8+(k-8) by omega,sum_range_add]
    simp only [levelNext,← mul_sum]
    have h₀ := b 8
    rw [Nat.cast_ofNat] at h₀
    linarith only [h₀,ht]

theorem levelFin (k : ℕ) : ∑ i : Fin (k+1), levelFee (k-i.val) ≤ 32/3 := by
  have t := levelBound (k+1)
  rw [← Fin.sum_univ_eq_sum_range] at t
  have h : ∑ i : Fin (k+1), levelFee (k-i.val) = ∑ i : Fin (k+1), levelFee i.val := by
    apply Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin (k+1)))
    intro i
    change levelFee (k-i.val) = levelFee i.rev.val
    rw [Fin.val_rev,show k+1-(i.val+1) = k-i.val by omega]
  exact h.trans_le t

#print axioms levelFin
end MIPStar.Connes.Phase3Obstruction
