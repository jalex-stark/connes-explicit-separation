import Connes.SquareExtract
import Deprecated.Connes.CrownWitness
import Deprecated.Connes.SquarePath

/-! Declarations formerly in `Connes.SquareExtract` that no main theorem uses. -/

/-! LINEAR §2. Assemble all cycles at the same source and normalize the
single rectangular state before the common spectral cut. -/
namespace MIPStar.Connes.Square

open Crown AltPort Matrix
noncomputable section
variable {n m d k : ℕ} {ε C : ℝ} {T : Rect d k} {c : Board n m}

/-- Amplitude budget with b bits for the propagation cost. -/
def err (t b : ℕ) := tiny ((t+11)*2+(b+13))

theorem err_small (t b : ℕ) : 256 * err t b ≤ 1 := by
  rw [show (256:ℝ) = 2^8 by norm_num]
  exact (tiny_mul (k := 0) (by omega)).trans (tiny_one 0)

theorem no_trial {t b : ℕ} (p : CanRead c C) (hc : C ≤ 2^b)
    (g : Rigidity (tiny t)) (ht : size T = 1) (s : Trial c T (err t b)) : False := by
  apply no_witness_dyadic g
  apply s.witness p ht (err_small t b) (tiny_pos _).le
  have h := mul_le_mul_of_nonneg_right hc s.pos
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  unfold err
  apply tiny_mul
  omega

end
end MIPStar.Connes.Square
