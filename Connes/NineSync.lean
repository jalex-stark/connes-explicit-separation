module

public import Connes.NineRead
public import Connes.NineGate
public import Connes.NineBob
public import Connes.MuxRules
public import Connes.Amplify.Table
public import Connes.Amplify.Labels
public import Connes.SquarePrecision

@[expose] public section
/-! NINE §3. Read equality on a whole group of answers at once.
Two off-diagonal blocks control the mirror cost of one outcome. -/
namespace MIPStar.Connes.Nine
open Matrix ThomGame.Analysis Square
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
