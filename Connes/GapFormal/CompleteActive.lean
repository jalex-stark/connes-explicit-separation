import Connes.GapFormal.GrovePrices
import Connes.GapFormal.RemoteCharge

/-! Dinur/paper/costgrove.tex eq:largeractive. Complete the
square in L−hD before averaging the two orientations. -/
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

/-- Solve the active quadratic bound by completing a square (eq:largeractive). -/
lemma square_active {l n D g : ℝ} (p : 0 ≤ l) (a : 0 ≤ n) (b : 0 ≤ D) (c : 0 ≤ g)
    (e : l ≤ g+(√(2*n)+√(3/2)*edge*D)^2+2*h*√l*D) :
    √l ≤ √(g + 2*n) + cutoffB*D := by
  let t := √(h^2+3/2*edge^2)
  have ep := edge_nn
  have hp := h_pos
  have ht : 0 ≤ t := sqrt_nonneg _
  have y : √(3/2)*edge ≤ t := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have f := mul_le_mul (sqrt_le_sqrt (le_add_of_nonneg_left c : 2*n ≤ g+2*n)) y
    (by positivity) (sqrt_nonneg _)
  suffices r : √l - h*D ≤ √(g+2*n)+t*D by
    unfold cutoffB
    unfold t at r
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  unfold t
  rw [sub_sq,sq_sqrt p,add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity)]
  rw [add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num)] at e
  unfold t at f
  linarith only [e,mul_le_mul_of_nonneg_right f b]

/-- Apply the triangle inequality to a root mean square over two orientations (eq:largeractive). -/
lemma root_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(((√a+√b)^2+(√c+√d)^2)/2) ≤ √((a+c)/2) + √((b+d)/2) := by
  have e : √a*√b+√c*√d ≤ √(a+c)*√(b+d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),add_sq,mul_pow,mul_pow,
      sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]
    have y := sq_nonneg (√a*√d-√c*√b)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd] at y
    linarith only [y]
  rw [sqrt_div (by positivity : 0 ≤ (√a+√b)^2+(√c+√d)^2),
    sqrt_div (by positivity : 0 ≤ a+c),sqrt_div (by positivity : 0 ≤ b+d),← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [sqrt_le_iff,add_sq,add_sq,add_sq,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith⟩

#print axioms square_active
#print axioms root_two
end Grove
end MIPStar.GapFormal.ScalePrice
