import Connes.GapFormal.InspectionFees

/-! Dinur/paper/costmoving.tex. Condition on a type and an address,
then choose line or batch independently on either side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
variable {X : Type} [Fintype X]

/-- Choose between two draws with the prescribed line share (sec:moving). -/
def blend (p q : Draw X) : Draw X where
  w x := W.u*p.w x+(1-W.u)*q.w x
  pos x := add_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le (p.pos _))
    (mul_nonneg (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le) (q.pos _))
  total := by
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,q.total]
    ring

/-- Expand the expectation under a two-draw mixture (sec:moving). -/
lemma blend_E (p q : Draw X) (f : X → ℝ) :
    (blend p q).E f = W.u*p.E f+(1-W.u)*q.E f := by
  simp only [Draw.E,blend,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Scalar variance under a draw is nonnegative (sec:moving). -/
lemma variance_pos (p : Draw X) (f : X → ℝ) : 0 ≤ Moving.variance p f := by
  have h := p.nn fun i => sq_nonneg (f i-p.E f)
  simp only [sub_sq,p.add,p.sub,p.const,p.scale',p.scale] at h
  unfold Moving.variance
  linarith only [h]

/-- The mixture variance dominates the weighted component variances (sec:moving). -/
lemma blend_variance (p q : Draw X) (f : X → ℝ) :
    W.u*Moving.variance p f+(1-W.u)*Moving.variance q f ≤ Moving.variance (blend p q) f := by
  have h := mul_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le
    (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le)) (sq_nonneg (p.E f-q.E f))
  simp only [Moving.variance,blend_E]
  linarith only [h]

namespace W

/-- Correlation bound for a line paired with one twelve-slot batch (sec:moving). -/
def sj := √(s₀/12)
/-- Balancing ratio for the two directed covariance bounds (sec:moving). -/
def ratio := u*sj/s₁

/-- The line and batch correlation allowance is positive (sec:moving). -/
lemma sj_pos : 0 < sj := by unfold sj; norm_num [s₀]
/-- The mixed correlation allowance is positive (sec:moving). -/
lemma s₁_pos : 0 < s₁ := by norm_num [s₁]
/-- The covariance balancing ratio is positive (sec:moving). -/
lemma ratio_pos : 0 < ratio := div_pos (mul_pos mixWeights.2.2.2.1 sj_pos) s₁_pos

/-- The reciprocal-weighted cross term saturates the mixed correlation allowance (sec:moving). -/
theorem ratio_exact : u*sj*ratio⁻¹ = s₁ := by
  have h := (mul_pos mixWeights.2.2.2.1 sj_pos).ne'
  rw [ratio,inv_div,mul_div_cancel₀ _ h]

/-- The line and complementary cross terms fit the same allowance (sec:moving). -/
theorem ratio_bound : u*s₀+(1-u)*sj*ratio ≤ s₁ := by
  rw [ratio,← mul_div_assoc]
  have h : sj^2 = s₀/12 := sq_sqrt (by norm_num [s₀])
  apply le_of_mul_le_mul_right _ s₁_pos
  rw [add_mul,div_mul_cancel₀ _ s₁_pos.ne']
  rw [show (1-u)*sj*(u*sj)=(1-u)*u*sj^2 by ring,h]
  norm_num [u,s₀,s₁]

end W

/-- P includes its orientation, J places the line first, and the pilot is the product of two
independent batches (sec:moving). -/
structure LocalTests (X : Type) [Fintype X] where
  line : Draw X
  batch : Draw X
  P : Draw (X × X)
  J : Draw (X × X)

namespace LocalTests
variable (d : LocalTests X)

/-- Independent pair of batch prompts used for the pilot (sec:moving). -/
def I := d.batch.product d.batch
/-- One marginal draw of a line or a batch (sec:moving). -/
def side := blend d.line d.batch
/-- Joint sampler for the four ordered combinations of prompt styles (sec:moving). -/
def pairs := blend (blend d.P d.J) (blend (d.J.map Prod.swap) d.I)

/-- Required marginals and covariance bounds for the line and batch tests (sec:moving). -/
structure Valid : Prop where
  lines : Coupled d.line d.line d.P W.s₀
  batches : Coupled d.line d.batch d.J W.sj

/-- Group both mixed orientations under the fair law (sec:moving). -/
lemma pairs_E (f : X × X → ℝ) :
    (d.pairs).E f = W.u^2*d.P.E f+2*W.u*(1-W.u)*(fair d.J).E f+(1-W.u)^2*d.I.E f := by
  simp only [pairs,blend_E,Draw.map_E,fair_E]
  ring

/-- Identify the scaled mixture weights with the physical P, J and I prices (sec:moving). -/
lemma priced (f : X × X → ℝ) :
    W.totalMix*d.pairs.E f = W.wp*d.P.E f+W.wj*(fair d.J).E f+W.wi*d.I.E f := by
  obtain ⟨_,_,_,_,_,hp,hj,hi⟩ := W.mixWeights
  rw [pairs_E,hp,hj,hi]
  ring

end LocalTests

#print axioms blend_variance
#print axioms W.ratio_exact
#print axioms W.ratio_bound
#print axioms LocalTests.priced
end MIPStar.GapFormal.ScalePrice
