import Connes.Dinur.Inspection
import Mathlib.Data.Nat.Choose.Sum

/-! Integer proof of the large mask inequalities, using the binomial
expansion of 15^K. There is no need to expand the million-column tail. -/
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

private theorem weighted_tail (K d : ℕ) (hd : d ≤ K) :
    12^K * (∑ i ∈ range d, K.choose i * 3^i) ≤ 12^d * 15^K := by
  have expand : (15 : ℕ)^K =
      ∑ i ∈ range (K+1), 3^i * 12^(K-i) * K.choose i := by
    simpa only [Nat.cast_id] using add_pow (3 : ℕ) 12 K
  rw [expand, Finset.mul_sum, Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ range d, 12^d * (3^i * 12^(K-i) * K.choose i)) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have aux : (12 : ℕ)^K ≤ 12^d * 12^(K-i) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_right (K.choose i * 3^i) aux).trans_eq (by ring)

/-- Applies to both first square stages in §7. -/
theorem mask_blocks (m n : ℕ) (hn : 0 < n) (hm : m ≤ 9*n) :
    Inspection.mask m (10*n) (2*n) := by
  have h : (2^m-1) * 12^(2*n) * 5^(10*n) < 16^(10*n) := by
    calc
      _ ≤ 2^(9*n) * 12^(2*n) * 5^(10*n) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans
          (Nat.pow_le_pow_right (by decide) hm)))
      _ = (2^9 * 12^2 * 5^10)^n := by rw [pow_mul, pow_mul, pow_mul, mul_pow, mul_pow]
      _ < (16^10)^n := pow_lt_pow_left₀ (by decide) (Nat.zero_le _) hn.ne'
      _ = 16^(10*n) := (pow_mul ..).symm
  let K := 10*n
  let d := 2*n
  let X := 2^m-1
  change X * (∑ i ∈ range d, K.choose i * 3^i) < 4^K
  apply Nat.lt_of_mul_lt_mul_left (a := 12^K)
  calc
    _ = X * (12^K * ∑ i ∈ range d, K.choose i * 3^i) := mul_left_comm _ _ _
    _ ≤ X * (12^d * 15^K) := Nat.mul_le_mul_left _ (weighted_tail K d (by unfold d K; omega))
    _ = X * 12^d * 5^K * 3^K := by rw [mul_assoc _ (5^K), ← mul_pow]; ring
    _ < 16^K * 3^K := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 12^K * 4^K := by rw [← mul_pow, ← mul_pow]; rfl

theorem first_binary : Inspection.mask 1176 3000 600 :=
  mask_blocks 1176 300 (by decide) (by decide)

theorem first_mixed : Inspection.mask 900000 1000000 200000 :=
  mask_blocks 900000 100000 (by decide) (by decide)

theorem fixed_39 : Inspection.mask 78 104 29 := by
  apply Inspection.code_check
  decide +kernel

theorem fixed_36 : Inspection.mask 72 104 31 := by
  apply Inspection.code_check
  decide +kernel

#print axioms mask_blocks
#print axioms first_mixed
#print axioms fixed_39
#print axioms fixed_36
end MIPStar.Connes.Dinur.BridgePath
