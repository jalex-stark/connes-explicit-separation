import Connes.GapFormal.GroveDesign

/-! Dinur/paper/costgrove.tex eq:largeractive. Coefficients for
combining the two stacks, with exact algebraic square roots. -/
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

/-- Product of the centered incidence ratio and the root cutoff (eq:largeractive). -/
def edge := ratio*√h
/-- Cutoff coefficient from the two exclusive branches (eq:largeractive). -/
def cutoffA := h + edge
/-- Cutoff coefficient after completing the active square (eq:largeractive). -/
def cutoffB := h + √(h^2 + 3/2*edge^2)

/-- The incidence correction is nonnegative (eq:largeractive). -/
lemma edge_nn : 0 ≤ edge := mul_nonneg ratio_nn (sqrt_nonneg _)
/-- The active cutoff is nonnegative (eq:largeractive). -/
lemma B_nn : 0 ≤ cutoffB := add_nonneg h_pos.le (sqrt_nonneg _)
/-- Bound the squared incidence multiplier rationally (eq:largeractive). -/
lemma ratio_cap : (1+ratio)^2 ≤ 102/100 := by
  have k : ratio ≤ 81/10000 := by rw [ratio,sqrt_le_iff]; norm_num [W.s₀]
  nlinarith [ratio_nn]

/-- Compare the exclusive coefficient with the chosen line cutoff (eq:largeractive). -/
theorem cutoff_cap : cutoffA ≤ W.cutoff := by
  rw [cutoffA,edge,ratio,← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),
    ← le_sub_iff_add_le',sqrt_le_iff]
  norm_num [h,W.s₀,W.cutoff]

/-- Combine two square roots with weight one half on the second term (eq:largeractive). -/
lemma root_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a+√b/2 ≤ √(3/2)*√(a+b/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sq_sqrt (by positivity)]
  nlinarith only [sq_sqrt ha,sq_sqrt hb,sq_nonneg (√a-√b)]

/-- Charge the two variation bounds together to the retained weight (eq:largeractive). -/
lemma stacked {x y a b n D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (ex : √x ≤ (1+ratio)*√a+edge*D) (ey : √y ≤ (1+ratio)*√b+edge*D)
    (hu : 51/100*(b/2+a) ≤ n) :
    x+y/2 ≤ (√(2*n)+√(3/2)*edge*D)^2 := by
  have r := ratio_nn
  have e := edge_nn
  have a' := (sq_sqrt hx).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ex 2)
  have b' := (sq_sqrt hy).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) ey 2)
  have p : (1+ratio)*√(a+b/2) ≤ √(2*n) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]
  have g := (mul_le_mul_of_nonneg_left (root_split ha hb)
    (show 0 ≤ 1+ratio by positivity))
  have i : 0 ≤ n := le_trans (by positivity) hu
  rw [add_sq,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sq_sqrt (by positivity)]
  have k : (1+ratio)*(√a+√b/2) ≤ √(3/2)*√(2*n) :=
    g.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left p (sqrt_nonneg _))
  rw [add_sq,mul_pow,sq_sqrt ha] at a'
  rw [add_sq,mul_pow,sq_sqrt hb] at b'
  linarith only [a',b',mul_le_mul_of_nonneg_right k (mul_nonneg e hd), hu,
    mul_le_mul_of_nonneg_right ratio_cap (show 0 ≤ a+b/2 by positivity)]

#print axioms cutoff_cap
#print axioms stacked
end Grove
end MIPStar.GapFormal.ScalePrice
