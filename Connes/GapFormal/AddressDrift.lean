import Connes.GapFormal.MatrixEvent

/-! Dinur/paper/costmoving.tex. Condition on a type and an address,
then choose line or batch independently on either side (sec:moving). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
open Real

section
variable {X : Type} [Fintype X]

/-- Choose between two draws with the prescribed line share. -/
def blend (p q : Draw X) : Draw X where
  w x := W.u*p.w x+(1-W.u)*q.w x
  pos x := add_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le (p.pos _))
    (mul_nonneg (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le) (q.pos _))
  total := by
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total,q.total]
    ring

/-- Expand the expectation under a two-draw mixture. -/
lemma blend_E (p q : Draw X) (f : X → ℝ) :
    (blend p q).E f = W.u*p.E f+(1-W.u)*q.E f := by
  simp only [Draw.E,blend,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Scalar variance under a draw is nonnegative. -/
lemma variance_pos (p : Draw X) (f : X → ℝ) : 0 ≤ Moving.variance p f := by
  have h := p.nn fun i => sq_nonneg (f i-p.E f)
  simp only [sub_sq,p.add,p.sub,p.const,p.scale',p.scale] at h
  unfold Moving.variance
  linarith only [h]

/-- The mixture variance dominates the weighted component variances. -/
lemma blend_variance (p q : Draw X) (f : X → ℝ) :
    W.u*Moving.variance p f+(1-W.u)*Moving.variance q f ≤ Moving.variance (blend p q) f := by
  have h := mul_nonneg (mul_nonneg W.mixWeights.2.2.2.1.le
    (sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le)) (sq_nonneg (p.E f-q.E f))
  simp only [Moving.variance,blend_E]
  linarith only [h]

namespace W

/-- Correlation bound for a line paired with one twelve-slot batch. -/
def sj := √(s₀/12)
/-- Balancing ratio for the two directed covariance bounds. -/
def ratio := u*sj/s₁

/-- The line and batch correlation allowance is positive. -/
lemma sj_pos : 0 < sj := by unfold sj; norm_num [s₀]
/-- The mixed correlation allowance is positive. -/
lemma s₁_pos : 0 < s₁ := by norm_num [s₁]
/-- The covariance balancing ratio is positive. -/
lemma ratio_pos : 0 < ratio := div_pos (mul_pos mixWeights.2.2.2.1 sj_pos) s₁_pos

/-- The reciprocal-weighted cross term saturates the mixed correlation allowance. -/
theorem ratio_exact : u*sj*ratio⁻¹ = s₁ := by
  have h := (mul_pos mixWeights.2.2.2.1 sj_pos).ne'
  rw [ratio,inv_div,mul_div_cancel₀ _ h]

/-- The line and complementary cross terms fit the same allowance. -/
theorem ratio_bound : u*s₀+(1-u)*sj*ratio ≤ s₁ := by
  rw [ratio,← mul_div_assoc]
  have h : sj^2 = s₀/12 := sq_sqrt (by norm_num [s₀])
  apply le_of_mul_le_mul_right _ s₁_pos
  rw [add_mul,div_mul_cancel₀ _ s₁_pos.ne']
  rw [show (1-u)*sj*(u*sj)=(1-u)*u*sj^2 by ring,h]
  norm_num [u,s₀,s₁]

end W

/-- P includes its orientation, J places the line first, and the pilot is the product of two
independent batches. -/
structure LocalTests (X : Type) [Fintype X] where
  line : Draw X
  batch : Draw X
  P : Draw (X × X)
  J : Draw (X × X)

namespace LocalTests
variable (d : LocalTests X)

/-- Independent pair of batch prompts used for the pilot. -/
def I := d.batch.product d.batch
/-- One marginal draw of a line or a batch. -/
def side := blend d.line d.batch
/-- Joint sampler for the four ordered combinations of prompt styles. -/
def pairs := blend (blend d.P d.J) (blend (d.J.map Prod.swap) d.I)

/-- Required marginals and covariance bounds for the line and batch tests. -/
structure Valid : Prop where
  lines : Coupled d.line d.line d.P W.s₀
  batches : Coupled d.line d.batch d.J W.sj

/-- Group both mixed orientations under the fair law. -/
lemma pairs_E (f : X × X → ℝ) :
    (d.pairs).E f = W.u^2*d.P.E f+2*W.u*(1-W.u)*(fair d.J).E f+(1-W.u)^2*d.I.E f := by
  simp only [pairs,blend_E,Draw.map_E,fair_E]
  ring

/-- Identify the scaled mixture weights with the physical P, J and I prices. -/
lemma priced (f : X × X → ℝ) :
    W.totalMix*d.pairs.E f = W.wp*d.P.E f+W.wj*(fair d.J).E f+W.wi*d.I.E f := by
  obtain ⟨_,_,_,_,_,hp,hj,hi⟩ := W.mixWeights
  rw [pairs_E,hp,hj,hi]
  ring

end LocalTests

end

/-! Dinur/paper/costmoving.tex, the two by two maximal correlation
calculation. Apply opposite scalar Young ratios on the two J orders (sec:moving). -/
namespace LocalTests

section
variable {X : Type} [Fintype X] {d : LocalTests X}
open W

/-- Bound the three covariance contributions by the weighted variances. -/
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

/-- Difference between a coupled product expectation and the product of its marginal means. -/
def gapAt (p q : Draw X) (r : Draw (X × X)) (f g : X → ℝ) :=
  r.E (fun z => f z.1*g z.2)-p.E f*q.E g

/-- Expand covariance by style pair, canceling the independent pilot term. -/
lemma split_gap (d : LocalTests X) (f g : X → ℝ) :
    gapAt d.side d.side d.pairs f g =
      u^2*gapAt d.line d.line d.P f g+
      u*(1-u)*gapAt d.line d.batch d.J f g+
      u*(1-u)*gapAt d.batch d.line (d.J.map Prod.swap) f g := by
  simp only [gapAt,side,pairs,LocalTests.I,blend_E,Draw.product_E,Draw.scale,Draw.scale']
  ring

variable (h : d.Valid)
include h

/-- The blended law has the specified first marginal. -/
lemma pair_left (f : X → ℝ) : d.pairs.E (fun z => f z.1) = d.side.E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.left,h.batches.left,h.batches.swap.left,
    Draw.product_E,Draw.const]
  ring

/-- The blended law has the same second marginal. -/
lemma pair_right (f : X → ℝ) : d.pairs.E (fun z => f z.2) = d.side.E f := by
  simp only [side,pairs,LocalTests.I,blend_E,h.lines.right,h.batches.right,h.batches.swap.right,
    Draw.product_E,Draw.const]
  ring

/-- Prove the mixed correlation bound using opposite Young weights on the mixed terms. -/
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

end

/-! Dinur/paper/costmoving.tex eq:mixroot. Allocate the actual rejection
loss on P and J and only the entropy cost on the pilot. -/
variable {X : Type} [Fintype X] (d : LocalTests X)
variable {A ι κ : Type} [Nonempty X] [Fintype A] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {G : Game X X A A} {t : Tariff} {f : Fees t}
  (S : Exposure G f.price ι κ)

/-- Combine scaled rejection and entropy costs for a pair draw. -/
def billed (p : Draw (X × X)) := t.k*E₂ p (Signal.loss S)+E₂ p S.D

/-- Weighted cost of the two active tests and the pilot's entropy. -/
def totalBill := W.wp*billed S d.P + W.wj*billed S (fair d.J)+W.wi*E₂ d.I S.D
/-- Pure line cost with the fixed midpoint rate. -/
def lineBill := (1+1/(f.tp-1))*E₂ d.P (Signal.loss S)+f.TP*E₂ d.P S.D

/-- Rejection on the pure line draw at a fixed center. -/
def pointCost (C : ι × κ → ℂ) := E₂ d.P (rejectAt S C)
/-- Joint rejection price for the active line and batch comparisons. -/
def jointCost (C : ι × κ → ℂ) :=
  W.wp*d.pointCost S C+W.wj*E₂ (fair d.J) (rejectAt S C)

/-- Midpoint computed on the line marginal alone. -/
def lineMid := d.line.center d.line S.u S.v
/-- Midpoint for the complete mixed marginal. -/
def mid := d.side.center d.side S.u S.v
/-- Variation of the mixed family about its midpoint. -/
def varAt := d.side.variation d.side S.u S.v (d.mid S)

/-- The combined mixture price is positive. -/
lemma price_pos : 0 < W.totalMix := by
  obtain ⟨hp,hj,hi,_⟩ := W.mixWeights
  unfold W.totalMix
  positivity

/-- The rejection mass under the mixed law is nonnegative. -/
lemma cost_nn : 0 ≤ E₂ d.pairs (Signal.loss S) := d.pairs.nn fun _ => event_nn _ _ _ _

/-- When the pilot loss vanishes, the weighted cost equals the scaled mixture cost. -/
lemma bills (hi : E₂ d.I (Signal.loss S) = 0) :
    d.totalBill S = W.totalMix*billed S d.pairs := by
  unfold totalBill billed E₂
  rw [mul_add W.totalMix,mul_left_comm W.totalMix t.k,d.priced,d.priced]
  unfold E₂ at hi
  rw [hi]
  ring

/-- Adding the pilot gives an upper bound on rejection at the common center. -/
lemma joint_le (C : ι × κ → ℂ) :
    d.jointCost S C ≤ W.totalMix*E₂ d.pairs (rejectAt S C) := by
  simp only [jointCost,pointCost,E₂,d.priced]
  exact le_add_of_nonneg_right (mul_nonneg W.mixWeights.2.2.1.le
    (d.I.nn fun _ => event_nn _ _ _ _))

/-- Transfer the mixed motion bound back to the two physical tests. -/
theorem actual_cost (hi : E₂ d.I (Signal.loss S) = 0) {C : ι × κ → ℂ}
    (he : E₂ d.pairs (rejectAt S C) ≤
      (1+1/(f.td-1))*E₂ d.pairs (Signal.loss S)+t.T*E₂ d.pairs S.D) :
    d.jointCost S C ≤ t.T*d.totalBill S := by
  rw [bills d S hi,mul_left_comm]
  refine (d.joint_le S C).trans (mul_le_mul_of_nonneg_left (he.trans ?_) price_pos.le)
  rw [billed,mul_add,← mul_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_right f.loss (d.cost_nn S)) _

/-- Apply the pure line estimate at its own midpoint. -/
theorem Valid.pure {d : LocalTests X} (h : d.Valid) :
    d.pointCost S (d.lineMid S) ≤ d.lineBill S := f.lines.fixed S h.lines

/-! Dinur/paper/costdirect.tex G_m. Restrict the displaced variance
to the pure line marginal before going to the line midpoint (sec:direct). -/

/-- Split variation around a fixed center into the two style contributions. -/
lemma blend_center (C : ι × κ → ℂ) :
    d.side.variation d.side S.u S.v C =
      W.u*d.line.variation d.line S.u S.v C+
      (1-W.u)*d.batch.variation d.batch S.u S.v C := by
  simp only [side,Draw.variation,Draw.spread,blend_E]
  ring

/-- The mixed spread pays for the displacement from the line midpoint. -/
lemma line_motion (C : ι × κ → ℂ) :
    W.u*N₂ (d.lineMid S-C) ≤ d.side.variation d.side S.u S.v C := by
  rw [blend_center,change_center S.u S.v d.line d.line C]
  have u := W.mixWeights.2.2.2.1.le
  have v := sub_nonneg.mpr W.mixWeights.2.2.2.2.1.le
  unfold lineMid
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (d.line.variation_nn ..)) u)
    (mul_nonneg v (d.batch.variation_nn ..))

/-- The line correlation and separation prices control pure line spread. -/
theorem Valid.line_spread {d : LocalTests X} (h : d.Valid) :
    d.line.variation d.line S.u S.v (d.lineMid S) ≤
      (628/1000)/(1-W.s₀)*E₂ d.P S.D :=
  local_drift S f.sep h.lines (by norm_num [W.s₀]) (by norm_num [W.s₀])

/-- Convert the mixed variance payment to the squared center displacement. -/
private lemma drift_identity (t : Tariff) (x : ℝ) :
    (1+t.c)*((628/1000)/(1-W.s₁)*x)/W.u =
      W.centerDrift t^2*(W.totalMix*x) := by
  have hu := W.mixWeights.2.2.2.1
  have ht := price_pos
  have hs : 0 < 1-W.s₁ := by norm_num [W.s₁]
  have hc := t.pos.2.1
  rw [W.centerDrift,sq_sqrt (by positivity)]
  field_simp

/-- The mixed price covers motion from the selected center to the line midpoint. -/
theorem Valid.movement {d : LocalTests X} (h : d.Valid)
    (hi : E₂ d.I (Signal.loss S) = 0) {C : ι × κ → ℂ}
    (hm : N₂ (C-d.mid S) ≤ t.c*d.varAt S) :
    N₂ (d.lineMid S-C) ≤ W.centerDrift t^2*(t.T*d.totalBill S) := by
  have hp := W.mixWeights.2.2.2.1
  have ht := t.pos.2.1
  have h₁ := keep_center S.u S.v d.side d.side hm
  have h₂ := local_drift S f.sep h.mixed W.s₁_pos.le (by norm_num [W.s₁])
  have he := (d.line_motion S C).trans (h₁.trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have hh := (le_div_iff₀' hp).mpr he
  rw [drift_identity] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [bills d S hi,mul_left_comm t.T]
  apply mul_le_mul_of_nonneg_left _ price_pos.le
  have hm' : E₂ d.pairs S.D ≤ billed S d.pairs :=
    le_add_of_nonneg_left (mul_nonneg t.pos.1.le (d.cost_nn S))
  exact hm'.trans (le_mul_of_one_le_left
    ((d.pairs.nn fun z => S.nonneg z.1 z.2).trans hm') f.fee.1)

/-- Joint rejection, movement relative to the actual midpoint, and movement relative to the line
midpoint for the same choice of center. -/
theorem Valid.centers {d : LocalTests X} (h : d.Valid)
    (hi : E₂ d.I (Signal.loss S) = 0) :
    ∃ C, d.jointCost S C ≤ t.T*d.totalBill S ∧
      N₂ (d.mid S-C) ≤ t.c*d.varAt S ∧
      N₂ (d.lineMid S-C) ≤ W.centerDrift t^2*(t.T*d.totalBill S) := by
  obtain ⟨C,he,hm⟩ := f.mixture.apply S h.mixed
  exact ⟨C,d.actual_cost S hi he,(Stack.flip_sub ..).trans_le hm,h.movement S hi hm⟩

end LocalTests

end MIPStar.GapFormal.ScalePrice
