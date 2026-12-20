import Connes.GapFormal.Blend

/-! Dinur/paper/costmoving.tex, the two by two maximal correlation
calculation. Apply opposite scalar Young ratios on the two J orders. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
namespace LocalTests
variable {X : Type} [Fintype X] {d : LocalTests X}

open W

/-- Bound the three covariance contributions by the weighted variances (sec:moving). -/
private lemma weighted {a b c d x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 2*|x| ≤ s₀*(a+b))
    (hj : 2*|y| ≤ sj*(ratio*a+ratio⁻¹*d))
    (hk : 2*|z| ≤ sj*(ratio⁻¹*c+ratio*b)) :
    2*|u^2*x+u*(1-u)*y+u*(1-u)*z| ≤
      s₁*(u*a+(1-u)*c+(u*b+(1-u)*d)) := by
  have h := mixWeights.2.2.2.1.le
  have hu := sub_nonneg.mpr mixWeights.2.2.2.2.1.le
  have hv := mul_nonneg h hu
  have hx := (abs_add_le (u^2*x+u*(1-u)*y) (u*(1-u)*z)).trans
    (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul (u^2),abs_mul (u*(1-u)) y,abs_mul (u*(1-u)) z,
    abs_of_nonneg hv,abs_of_nonneg (sq_nonneg u)] at hx
  have he := mul_le_mul_of_nonneg_right ratio_bound (mul_nonneg h (add_nonneg ha hb))
  have he' := congrArg (fun r => r*((1-u)*(c+d))) ratio_exact
  linarith only [hx,he,he',mul_le_mul_of_nonneg_left hp (sq_nonneg u),
    mul_le_mul_of_nonneg_left hj hv,mul_le_mul_of_nonneg_left hk hv]

/-- Difference between a coupled product expectation and the product of its marginal means
(sec:moving). -/
def gapAt (p q : Draw X) (r : Draw (X × X)) (f g : X → ℝ) :=
  r.E (fun z => f z.1*g z.2)-p.E f*q.E g

/-- Expand covariance by style pair, canceling the independent pilot term (sec:moving). -/
lemma split_gap (d : LocalTests X) (f g : X → ℝ) :
    gapAt d.side d.side d.pairs f g =
      u^2*gapAt d.line d.line d.P f g+
      u*(1-u)*gapAt d.line d.batch d.J f g+
      u*(1-u)*gapAt d.batch d.line (d.J.map Prod.swap) f g := by
  simp only [gapAt,side,pairs,LocalTests.I,blend_E,Draw.product_E,Draw.scale,Draw.scale']
  ring

variable (h : d.Valid)
include h

/-- The blended law has the specified first marginal (sec:moving). -/
lemma pair_left (f : X → ℝ) : d.pairs.E (fun z => f z.1) = d.side.E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.left,h.batches.left,h.batches.swap.left,
    Draw.product_E,Draw.const]
  ring

/-- The blended law has the same second marginal (sec:moving). -/
lemma pair_right (f : X → ℝ) : d.pairs.E (fun z => f z.2) = d.side.E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.right,h.batches.right,h.batches.swap.right,
    Draw.product_E,Draw.const]
  ring

/-- Prove the mixed correlation bound using opposite Young weights on the mixed terms
(sec:moving). -/
theorem Valid.mixed : Coupled d.side d.side d.pairs W.s₁ := by
  refine ⟨pair_left h,pair_right h,?_⟩
  intro f g a ha
  change 2*|gapAt d.side d.side d.pairs f g| ≤ _
  rw [split_gap]
  have hj := h.batches.cov f g (a*ratio) (mul_pos ha ratio_pos)
  have hk := h.batches.swap.cov f g (a*ratio⁻¹) (mul_pos ha (inv_pos.mpr ratio_pos))
  rw [mul_inv] at hj
  rw [mul_inv,inv_inv] at hk
  refine le_trans (weighted (mul_nonneg ha.le (variance_pos d.line f))
    (mul_nonneg (inv_nonneg.mpr ha.le) (variance_pos d.line g))
    (c:=a*Moving.variance d.batch f) (d:=a⁻¹*Moving.variance d.batch g)
    (h.lines.cov _ _ _ ha) ?_ ?_) ?_
  · unfold gapAt
    linarith only [hj]
  · unfold gapAt
    linarith only [hk]
  · apply mul_le_mul_of_nonneg_left _ s₁_pos.le
    unfold side
    linarith only [mul_le_mul_of_nonneg_left (blend_variance d.line d.batch f) ha.le,
      mul_le_mul_of_nonneg_left (blend_variance d.line d.batch g) (inv_nonneg.mpr ha.le)]

end LocalTests
#print axioms LocalTests.split_gap
#print axioms LocalTests.Valid.mixed
end MIPStar.GapFormal.ScalePrice
