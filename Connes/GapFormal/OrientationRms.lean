import Connes.GapFormal.ActiveSum

/-! Dinur/paper/costgrove.tex eq:largeractive. Combine two
orientations by quadratic means, including vanishing costs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Combine the two oriented estimates and collect the error term on the left (eq:largeractive). -/
lemma combine_two {l r a b x y c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (e : √l ≤ √a+c*(√l+√x)) (f : √r ≤ √b+c*(√r+√y)) :
    (1-c)*√((l+r)/2) ≤ √((a+b)/2)+c*√((x+y)/2) := by
  have g : √((l+r)/2) ≤
      √(((√a+c*(√l+√x))^2+(√b+c*(√r+√y))^2)/2) := by
    apply sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (add_le_add
      ((sqrt_le_iff.mp e).2) ((sqrt_le_iff.mp f).2)) (by norm_num)
  have t := root_two ha (sq_nonneg (c*(√l+√x))) hb (sq_nonneg (c*(√r+√y)))
  rw [sqrt_sq (by positivity),sqrt_sq (by positivity),mul_pow,mul_pow c,
    ← mul_add, mul_div_assoc, sqrt_mul (sq_nonneg c),sqrt_sq hc] at t
  have p := (g.trans t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (root_two hl hx hr hy) hc))
  linarith only [p]

#print axioms combine_two
end Grove
end MIPStar.GapFormal.ScalePrice
