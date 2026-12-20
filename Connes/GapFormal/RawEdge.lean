import Connes.GapFormal.RawGate

/-! costgrove.tex eq:largeractive. Keep the terminal ratio and widen the active component. -/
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
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real
/-- Incidence correction at the raw collision rate (eq:largeractive). -/
def tipEdge := ratio*√err
/-- Active cutoff after completing the raw quadratic (eq:largeractive). -/
def tip := err + √(err^2 + 3/2*tipEdge^2)

/-- The incidence correction is nonnegative (eq:largeractive). -/
lemma tipEdge_nn : 0 ≤ tipEdge := mul_nonneg ratio_nn (sqrt_nonneg _)
/-- Combine both raw variation bounds with the retained mass (eq:largeractive). -/
lemma pack_two {x y a b n D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (ex : √x ≤ (1+ratio)*√a+tipEdge*D) (ey : √y ≤ (1+ratio)*√b+tipEdge*D)
    (hu : 51/100*(b/2+a) ≤ n) :
    x+y/2 ≤ (√(2*n)+√(3/2)*tipEdge*D)^2 := by
  have r := ratio_nn
  have e := tipEdge_nn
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
/-- Solve the active quadratic for the root loss (eq:largeractive). -/
lemma act_root {l n D g : ℝ} (p : 0 ≤ l) (a : 0 ≤ n) (b : 0 ≤ D) (c : 0 ≤ g)
    (e : l ≤ g+(√(2*n)+√(3/2)*tipEdge*D)^2+2*err*√l*D) :
    √l ≤ √(g + 2*n) + tip*D := by
  let t := √(err^2+3/2*tipEdge^2)
  have ep := tipEdge_nn
  have hp := err_pos
  have ht : 0 ≤ t := sqrt_nonneg _
  have y : √(3/2)*tipEdge ≤ t := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have f := mul_le_mul (sqrt_le_sqrt (le_add_of_nonneg_left c : 2*n ≤ g+2*n)) y
    (by positivity) (sqrt_nonneg _)
  suffices r : √l - err*D ≤ √(g+2*n)+t*D by
    unfold tip
    unfold t at r
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  unfold t
  rw [sub_sq,sq_sqrt p,add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity)]
  rw [add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num)] at e
  unfold t at f
  linarith only [e,mul_le_mul_of_nonneg_right f b]

/-- The resulting cutoff is nonnegative (eq:largeractive). -/
lemma tip_nn : 0 ≤ tip := add_nonneg err_pos.le (sqrt_nonneg _)

/-- The raw feedback slope covers the cutoff (eq:largeractive). -/
lemma tip_cap : tip ≤ slope := by
  rw [tip,← le_sub_iff_add_le',sqrt_le_iff,tipEdge,mul_pow,
    sq_sqrt err_pos.le,ratio,sq_sqrt (by norm_num [W.s₀])]
  norm_num [err,W.s₀,slope]

#print axioms act_root
#print axioms tip_cap
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
