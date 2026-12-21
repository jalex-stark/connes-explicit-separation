import Connes.GapFormal.OneMask
import Connes.GapFormal.MaskLaw

/-! Dinur/paper/costrest.tex eq:inspect. Sum the entropy budgets for the
actual mask law. The common tangent becomes exact at the global mass. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G H : Game X Y A B} {a : Active X Y}
  {q t U p : ℝ} {k : X → Y → A → B → ℝ} (S : Play n X Y A B ι κ)

/-- An affine bound valid for each mask separately (eq:inspect). -/
theorem UnitCost.integrate (h : UnitCost H k t) (l : SkipLaw G H a q U)
    (hc : Comparison G) (hq : q ∈ Set.Icc (0:ℝ) 1) (hn : 0 ≤ t) (hp : 0 < p)
    (b : Mask n) :
    payment G a S q k b ≤
      t * (2*(p*expect (copies n G) (maskProb a q b)-(Real.log p+1)*passMask G a S q b)) := by
  let T := Coin.inspected b
  unfold payment passMask
  rw [← l.resample b (score G S k T),← l.resample b (given G S T),
    ← expect_scale,← expect_scale (copies n G) (Real.log p+1),← expect_sub,
    ← expect_scale (copies n G) 2,← expect_scale (copies n G) t]
  apply expect_mono
  intro z
  have hz : 0 ≤ maskProb a q b z := Coin.inspect_nn _ (a.word_bounds z) hq _
  refine (mul_le_mul_of_nonneg_left (h.mask S l.total hc hn hp T z) hz).trans_eq ?_
  unfold budget T
  ring

/-- Whole inspection inequality with one entropy charge and the tilted mass (eq:inspect). -/
theorem UnitCost.all (h : UnitCost H k t) (l : SkipLaw G H a q U)
    (ht : G.total ≠ 0) (hc : Comparison G) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 ≤ t) (hp : 0 < passed G a S q) :
    (∑ b, payment G a S q k b) ≤
      t * (2*(-passed G a S q*Real.log (passed G a S q))) := by
  have he := sum_le_sum (s := univ) fun b _ => h.integrate S l hc hq hn hp b
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,masks_one _ _ q ht,masks_pass] at he
  exact he.trans_eq (by ring)

end MIPStar.GapFormal.ScalePrice
