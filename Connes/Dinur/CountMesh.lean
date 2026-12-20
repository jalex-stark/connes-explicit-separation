import Connes.Dinur.CountDual

/-! A rational mesh for a hypergeometric miss probability. The tail bound
uses monotonicity of f times the probability once f is large. -/
namespace MIPStar.Connes.Dinur.CountLaw
open Real
noncomputable section
set_option maxHeartbeats 800000

def Near (N S j f u : ℕ) : Prop :=
  (u:ℝ) ≤ S * avoid N j f ∧ S * avoid N j f ≤ (u:ℝ)+f

theorem initial {N j : ℕ} (hj : j ≤ N) (S : ℕ) : Near N S j 0 S := by
  simp [Near,avoid_zero hj]

theorem advance {N S j f u : ℕ} (hf : f < N) (a : Near N S j f u) :
    Near N S j (f+1) (u * (N-f-j) / (N-f)) := by
  by_cases h : j ≤ N-f
  · have pos : 0 < (N:ℝ) - f := sub_pos.mpr (by exact_mod_cast hf)
    have small : 0 ≤ (N:ℝ) - f - j := sub_nonneg.mpr (by
      rw [← Nat.cast_sub hf.le]; exact_mod_cast h)
    have e := more_losses hf h
    let q := u * (N-f-j) / (N-f)
    have lo : (q:ℝ) * ↑(N-f) ≤ (u:ℝ) * ↑(N-f-j) := by
      exact_mod_cast Nat.div_mul_le_self (u * (N-f-j)) (N-f)
    have hi : (u:ℝ) * ↑(N-f-j) < ((q:ℝ)+1)*↑(N-f) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < N-f by omega)).mp (Nat.lt_succ_self q)
    rw [Nat.cast_sub h,Nat.cast_sub hf.le] at lo hi
    have es := congrArg (fun x : ℝ => S*x) e
    change Near N S j (f+1) q
    unfold Near
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · apply le_of_mul_le_mul_right _ pos
      linarith only [lo,mul_le_mul_of_nonneg_right a.1 small,es]
    · apply le_of_mul_le_mul_right _ pos
      linarith only [hi,mul_le_mul_of_nonneg_right a.2 small,es,
        show (0:ℝ) ≤ f*(j:ℝ) by positivity]
  · have h₁ : N-f-j=0 := by omega
    have h₂ : N-(f+1)<j := by omega
    simp [Near,h₁,avoid_large h₂]
    positivity

def term (N j W C f : ℕ) : ℝ :=
  avoid N j f * ((C:ℝ) - f*W)

theorem lower {N S j f u : ℕ} (a : Near N S j f u) (W C : ℕ) :
    (C:ℝ)*u - f*(W*((f:ℝ)+u)) ≤ S * term N j W C f := by
  unfold term
  linarith only [mul_le_mul_of_nonneg_left a.1 (Nat.cast_nonneg (α:=ℝ) C),
    mul_le_mul_of_nonneg_left a.2 (show (0:ℝ) ≤ (f:ℝ)*W by positivity)]

theorem after_peak {N j f k : ℕ} (peak : N ≤ f*j) (hl : f ≤ k) (hu : k ≤ N) :
    (k:ℝ)*avoid N j k ≤ f*avoid N j f := by
  induction k, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply le_trans _ (ih (by omega))
    have hkn : k < N := by omega
    by_cases h : j ≤ N-k
    · have e := more_losses hkn h
      have v : (N:ℝ) ≤ k*(j:ℝ) := by exact_mod_cast peak.trans (Nat.mul_le_mul_right j hk)
      apply le_of_mul_le_mul_right _ (sub_pos.mpr (show (k:ℝ) < N by exact_mod_cast hkn))
      rw [mul_assoc,e,Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_right v (avoid_nonneg N j k),
        mul_nonneg (show (0:ℝ) ≤ k+(j:ℝ) by positivity) (avoid_nonneg N j k)]
    · have hv : N-(k+1) < j := by omega
      rw [avoid_large hv,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (avoid_nonneg _ _ _)

theorem tail {N S j f k u : ℕ} (a : Near N S j f u) (peak : N ≤ f*j)
    (hl : f ≤ k) (hu : k ≤ N) (W C : ℕ) :
    0 - f*(W*((f:ℝ)+u)) ≤ S * term N j W C k := by
  unfold term
  linarith only [mul_le_mul_of_nonneg_left (after_peak peak hl hu)
        (show (0:ℝ) ≤ (W:ℝ)*S by positivity),
    mul_le_mul_of_nonneg_left a.2 (show (0:ℝ) ≤ (f:ℝ)*W by positivity),
    mul_nonneg (show (0:ℝ) ≤ (C:ℝ)*S by positivity) (avoid_nonneg N j k)]

#print axioms advance
#print axioms lower
#print axioms after_peak
#print axioms tail
end
end MIPStar.Connes.Dinur.CountLaw
