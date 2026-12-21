import Connes.Weighted.Moves

/-! Weighted form of the rotations and the ten unordered lamp pairs of
CrownPairs.lean. After this step the five-power gap uses only the
right-weighted section tests of FiveSharp. -/

namespace MIPStar.Connes.Weighted

open Crown ConnesSeven AltPort FiveSharp

variable {d : ℕ} {D : CMatrix d} {x y r x' y' : UnitaryMatrix d} {ε α β : ℝ}

structure LocalPair (D : CMatrix d) (ε : ℝ) (x y : UnitaryMatrix d) : Prop where
  first : Measured D ε (ck (ck x y) x) 1
  second : Measured D ε (ck (ck x y) y) 1

namespace LocalPair

theorem diag (D : CMatrix d) (x : UnitaryMatrix d) : LocalPair D 0 x x := by
  constructor <;>
    rw [show ck x x = 1 by rw [ck, mul_inv_cancel],
      show ck (1 : UnitaryMatrix d) x = 1 by simp [ck]] <;>
    exact Measured.one D

end LocalPair

namespace Basic

variable {B : Base d} (h : Basic B D ε)
include h

theorem pow_b : Measured D (3*ε) (B.b^19) 1 := by
  have m := h.order.conj B.y
  rw [ad_pow, ad_one] at m
  exact m.mono (by linarith only [h.y])

theorem pow_c : Measured D (5*ε) (B.c^19) 1 := by
  have m := h.pow_b.conj B.y
  rw [ad_pow, ad_one] at m
  exact m.mono (by linarith only [h.y])

end Basic
end MIPStar.Connes.Weighted
