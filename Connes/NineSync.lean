import Connes.NineRead
import Connes.NineReturn
import Connes.NineBob
import Connes.MuxRules
import Connes.Amplify.Table
import Connes.Amplify.Labels
import Connes.SquarePrecision

/-! NINE §3. Read equality on a whole group of answers at once.
Two off-diagonal blocks control the mirror cost of one outcome. -/
namespace MIPStar.Connes.Nine
open Matrix AltPort Square
open Mux (Meter)
open Win (sign colsign)
noncomputable section

theorem two_blocks {d k : ℕ} {T : Rect d k} {δ : ℝ} {P : M d} {Q : M k}
    (h : size (P*T*(1-Q)) ≤ δ) (w : size ((1-P)*T*Q) ≤ δ) :
    Square.Close (2*δ) (P*T) (T*Q) := by
  rw [Square.Close,show P*T-T*Q = P*T*(1-Q) - (1-P)*T*Q by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one]; abel]
  exact (size_sub_le _ _).trans (by linarith)

namespace Raw

end Raw
end
end MIPStar.Connes.Nine
