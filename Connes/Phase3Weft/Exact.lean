import Connes.Phase3Weft.Strong

/-! Price the sampling mass and the actual reading constant together.
The only input about the group relations is a reading implication at
a positive real constant. No rounding of that cost is needed. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset
noncomputable section
variable {n m l t d k r w : ℕ} {C : ℝ} {s : Layout n l t} {c : Board n m}
set_option maxHeartbeats 1800000

theorem scale_charge {N A B L : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (cost : A*(4*C^2)*N ≤ B*2^w)
    (charge : L ≤ N*tiny (2*r+w)) :
    A*L ≤ B*(tiny r/(2*C))^2 := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*C^2)).mp
  calc
    4*C^2*(A*L) ≤ 4*C^2*(A*(N*tiny (2*r+w))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left charge hA) (by positivity)
    _ = A*(4*C^2)*N*tiny (2*r+w) := by ring
    _ ≤ B*2^w*tiny (2*r+w) := mul_le_mul_of_nonneg_right cost (tiny_pos _).le
    _ = B*(tiny r)^2 := by rw [mul_assoc,tiny_shift,tiny_pow,Nat.mul_comm 2 r]
    _ = 4*C^2*(B*(tiny r/(2*C))^2) := by field_simp; ring

end
end MIPStar.Connes.Phase3Weft
