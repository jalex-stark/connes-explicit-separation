import Connes.SquareExtract
import Connes.SquareGame
import Connes.SquareScore
import Connes.Dilate.Main

/-! RELATIVE §5. Transfer an arbitrary rectangular exclusion threshold,
without rounding. The same interface accommodates answer compression. -/
namespace MIPStar.Connes.Square

open Crown AltPort
noncomputable section

variable {d k m n r b w a : ℕ} {c : Board n m} {T : Rect d k} {C ε : ℝ}

theorem at_precision (s : Trial c T ε) (hp : CanRead c C) (hc : C ≤ 2^b)
    (ht : size T = 1) (hε : ε ≤ tiny (r+(b+13))) : Witness (tiny r) := by
  have u : 256*ε ≤ 1 := by
    rw [show (256:ℝ) = 2^8 by norm_num]
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans
      ((tiny_mul (k := 0) (by omega)).trans (tiny_one 0))
  apply s.witness hp ht u (tiny_pos _).le
  have v := mul_le_mul hc hε s.pos (by positivity)
  apply (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  exact tiny_mul (by omega)

theorem to_amplitude {x : ℝ} (hx : 0 ≤ x)
    (h : x^2 ≤ 2^w * tiny (a*2+w)) : x ≤ tiny a := by
  apply (sq_le_sq₀ hx (tiny_pos _).le).mp
  rw [tiny_pow]
  exact h.trans (tiny_mul (by omega))

end
end MIPStar.Connes.Square
