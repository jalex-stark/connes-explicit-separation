import Connes.LowerBd.Pair
import Connes.LowerBd.Viable
import Connes.LowerBd.Five

/-!
# Combining the obstructions

Each question-answer product is at least twelve. The unrounded and
fixed-length communication bounds follow.
-/

namespace MIPStar.LowerBd
noncomputable section

/-- Elementary necessary conditions, included here to make the proof self-contained. -/
theorem basic_sizes (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    3 ≤ C.nX ∧ 3 ≤ C.nY ∧ 2 ≤ C.nA ∧ 2 ≤ C.nB := by
  have h : ¬ Winner C.toGame := fun e => hq.ne e.values.2
  have h' : ¬ Winner (flip C.toGame) := fun e => h e.back
  have he := flip_one (G := C.toGame) hc
  have hw := game_scale C
  have hx : ¬ C.nX ≤ 2 := fun g => h (pair_winner hw hc g)
  have hy : ¬ C.nY ≤ 2 := fun g => h' (pair_winner hw.flip he g)
  have ha : ¬ C.nA ≤ 1 := fun g => h (solo_winner hw hc g)
  have hb : ¬ C.nB ≤ 1 := fun g => h' (solo_winner hw.flip he g)
  omega

theorem side_size {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    (h₃ : m ≤ 3 → 4 ≤ k) (h₂ : k ≤ 2 → 6 ≤ m) : 12 ≤ m*k := by
  rcases le_or_gt k 2 with h | h
  · exact Nat.mul_le_mul (h₂ h) hk
  rcases le_or_gt m 3 with g | g
  · exact Nat.mul_le_mul hm (h₃ g)
  exact Nat.mul_le_mul g h

/-- A lower bound for each local question-answer product separately. -/
theorem local_products (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    12 ≤ C.nX * C.nA ∧ 12 ≤ C.nY * C.nB := by
  obtain ⟨hx, hy, ha, hb⟩ := basic_sizes C hc hq
  obtain ⟨u, v⟩ := three_needs_four C hc hq
  obtain ⟨p, q⟩ := binary_needs_six C hc hq
  exact ⟨side_size hx ha u p, side_size hy hb v q⟩

/-- Minimum number of possible tuples, counting zero-weight question pairs as well. -/
theorem total_size (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    144 ≤ C.nX * C.nY * C.nA * C.nB := by
  obtain ⟨hx, hy⟩ := local_products C hc hq
  rw [mul_right_comm C.nX, mul_assoc]
  exact Nat.mul_le_mul hx hy

/-- Unrounded cost in bits, with one logarithm for each alphabet. -/
theorem total_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    Real.logb 2 144 ≤ Real.logb 2 C.nX + Real.logb 2 C.nY +
      Real.logb 2 C.nA + Real.logb 2 C.nB := by
  have h : (144 : ℝ) ≤ (C.nX : ℝ) * C.nY * C.nA * C.nB := by
    exact_mod_cast total_size C hc hq
  obtain ⟨hx, hy, ha, hb⟩ := basic_sizes C hc hq
  have h' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) h
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)] at h'
  exact h'

/-- Rounding up the fixed binary encoding of each alphabet separately. -/
theorem fixed_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    8 ≤ Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB := by
  have h := total_size C hc hq
  apply le_trans (show 8 ≤ Nat.clog 2 144 by decide)
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add, pow_add, pow_add]
  apply h.trans
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
    (Nat.le_pow_clog (by decide) _)) (Nat.le_pow_clog (by decide) _))
      (Nat.le_pow_clog (by decide) _)

end
end MIPStar.LowerBd
