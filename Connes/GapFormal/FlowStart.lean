import Connes.GapFormal.FlowStop

/-! costblock.tex eq:common. At one point the term due to any
right action depends on the mean effect alone. -/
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

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (T X : Op ι) (V : Action F ι)

section

/-- Reduction in squared discrepancy due to a common right action. -/
def refund (X M U : Op ι) := 2*tr (X*M*X*U) - sqF (X*U)

omit [Nonempty F] in
/-- Expand one squared discrepancy using the physical projector. -/
lemma loss_one (b : Xᴴ = X) (x : Point F) (l : Line F) (i : F) :
    sqF (errorAt S X V x l i) =
      tr (letter S x l i*(X*X)) - refund X (letter S x l i) (V x i) := by
  have q := letter_orth S x l i
  have e : sqF (letter S x l i * X) = tr (letter S x l i*(X*X)) := by
    rw [sqF,dot,conjTranspose_mul,b,q.star,← Matrix.mul_assoc,
      Matrix.mul_assoc X (letter S x l i) (letter S x l i),q.sq,Matrix.mul_assoc,
        rotate X,Matrix.mul_assoc]
  rw [errorAt,diff,e,dot,conjTranspose_mul,b,q.star,refund]
  simp only [Matrix.mul_assoc]
  ring

omit [Nonempty F] in
/-- The average reduction depends only on the mean point effect. -/
lemma refund_mean (x : Point F) (i : F) :
    (S.lines x).E (fun l => refund X (letter S x l i) (V x i)) =
    refund X ((S.M x).E i) (V x i) := by
  simp only [refund,Draw.sub,Draw.scale,Draw.const,← mixed_trace,m_right,m_left]
  rfl

/-- Write the effort as the input mass minus the total reduction. -/
lemma effort_eq (b : Xᴴ = X) : 2*effort S X V = tr (X*X) -
    (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (V x i)) := by
  have e : sumE S (fun x l i => tr (letter S x l i*(X*X))) = tr (X*X) := by
    rw [← tr_agg,← agg_r,agg_letter,Matrix.one_mul]
  rw [effort,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),← e]
  simp only [sumE,loss_one S X V b,sum_sub_distrib,Draw.sub,Draw.sum,refund_mean]

omit [Nonempty F] in
/-- The primary mean measurement is a feasible common action. -/
lemma primary_valid : Valid (primary S) :=
  ⟨mean_pos S,fun x => (S.M x).sum_eq_one.le⟩

end

/-! costweighted.tex eq:deduct and costreuse.tex with costflow.tex, eq:stopflow. The incoming
common-action energy and an explicit terminal action. -/

/-- Trace contribution of the difference between the two averaging channels. -/
def drift := tr (X * (D S X - L S X))

/-- The directional correction is nonnegative. -/
lemma drift_nn (a : 0 ≤ X) : 0 ≤ drift S X :=
  positive_pair a (sub_nonneg.mpr (compare_channels S X a))

/-- Evaluate the reduction for the mean action itself. -/
lemma self_refund (a : Xᴴ = X) {M : Op ι} (m : Mᴴ = M) :
    refund X M M = 2*tr (X*(M*X*M)) - tr (M*1*M*(X*X)) := by
  rw [refund,effect_square X m,a]
  simp only [Matrix.mul_assoc]

/-- Expand the mean channel trace as a sum over point effects. -/
lemma L_pair :
    tr (X*L S X) = (Pts).E (fun x => ∑ i, tr (X*(S.M x).E i*X*(S.M x).E i)) := by
  simp only [L,← m_left,mixed_trace,Matrix.mul_sum,tr_sum,Matrix.mul_assoc]

/-- Compute the exact effort for the primary common action. -/
lemma effort_mean (a : Xᴴ = X) :
    2*effort S X (primary S) = 2*energy S X + 2*drift S X - tr (C₁*(X*X)) := by
  have h : (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (primary S x i)) =
      2*tr (X*L S X)-tr (L S 1*(X*X)) := by
    simp only [primary,self_refund X a (mean_star _ _ _),L,← m_left,← m_right,
      mixed_trace,Matrix.mul_sum,Matrix.sum_mul,tr_sum,sum_sub_distrib]
    simp only [← Finset.mul_sum,
      Draw.scale,Draw.sub]
  rw [effort_eq _ _ _ a,h,L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,
    energy,drift,Matrix.mul_sub,tr_sub]
  ring

/-- Bound the reduction for any common action by a mean sandwich. -/
lemma refund_cap (b : 0 ≤ X) {M U : Op ι} (m : Mᴴ = M) (h : Uᴴ = U) :
    refund X M U ≤ tr (X*M*X*M) := by
  have g := sqF_nn (sandwich b M - sandwich b U)
  rw [diff,sand_sq b m,sand_sq b h,sand_dot b m] at g
  have e := tr_sq_le (X*U)
  rw [← Matrix.mul_assoc] at e
  unfold refund
  linarith only [g,e]

/-- Every common action pays for the energy and directional correction. -/
lemma incoming (b : 0 ≤ X) (v : Valid V) :
    energy S X + drift S X ≤ 2*effort S X V := by
  rw [energy,drift,Matrix.mul_sub,tr_sub,effort_eq S X V b.posSemidef.isHermitian.eq,L_pair]
  rw [sub_add_sub_cancel]
  exact sub_le_sub_left (Draw.mono _ fun x => sum_le_sum fun i _ =>
    refund_cap X b (mean_star S x i) (v.herm x i)) _

/-! Directional fluctuation of an effect and the terminal cost,
costreuse.tex following eq:returnscalar. -/

/-- Deviation of a line outcome from its point mean. -/
def fluct (x : Point F) (l : Line F) (i : F) :=
  letter S x l i - (S.M x).E i

omit [Nonempty F] in
/-- Every line deviation is Hermitian. -/
lemma fluct_star (x : Point F) (l : Line F) (i : F) :
    (fluct S x l i)ᴴ = fluct S x l i := by
  rw [fluct,conjTranspose_sub,mean_star,(letter_orth S x l i).star]

omit [DecidableEq ι] in
/-- Expand the average of the centered sandwiches. -/
lemma scatter (p : Draw A) (Y : A → Op ι) :
    mix p.w (fun i => (Y i-mix p.w Y)*X*(Y i-mix p.w Y)) =
    mix p.w (fun i => Y i*X*Y i) - mix p.w Y*X*mix p.w Y := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,m_sub,m_left,m_right,m_const]
  abel

/-- Express the difference of channels using the line deviations. -/
lemma fluct_pair : D S X-L S X =
    agg S fun x l i => fluct S x l i*X*fluct S x l i := by
  rw [D,L,← m_sub,agg]
  apply m_cong
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ =>
    (scatter X (S.lines x) (fun l => letter S x l i)).symm

omit [DecidableEq ι] in
/-- Bound a single mixed directional trace by its square contribution. -/
lemma drift_atom (b : Xᴴ = X) {U : Op ι} (u : Uᴴ = U) :
    tr (X*(U*X*U)) ≤ tr (U*(X*X)*U) := by
  have e := tr_sq_le (X*U)
  rw [sqF,dot,conjTranspose_mul,b,u] at e
  simpa only [Matrix.mul_assoc] using e

/-- Pay for the directional correction using the primary variance. -/
lemma drift_le (b : Xᴴ = X) : drift S X ≤ tr (C₁*(X*X)) := by
  rw [drift,← fluct_mass,fluct_pair,fluct_pair,agg_l,tr_agg,tr_agg]
  exact sum_mono S fun x l i => drift_atom X b (fluct_star S x l i)

/-- Test the stopping inequality with the primary common action. -/
theorem Stopped.test (k : Stopped S T) (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) ≤ lam*energy S X + lam/2*tr (C₁*(X*X)) := by
  have h := k b (primary_valid S)
  have e := effort_mean S X b.posSemidef.isHermitian.eq
  have f := drift_le S X b.posSemidef.isHermitian.eq
  linarith only [h,congrArg (fun t : ℝ => lam*t) e,
    mul_le_mul_of_nonneg_left f lam_pos.le]

end Flow
end

/-! costreuse.tex eq:returnscalar with costrest.tex parameters.
Use the same truncated gain at the second penalty. -/
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open Penalty

variable {x y r : ℝ}

/-- Expansion factor for the second penalty. -/
def stretch : ℝ := 404/100
/-- Inverse squared expansion used to weight the return. -/
def decay := 1/stretch^2
/-- Fraction of the cubic term charged immediately. -/
def spend : ℝ := 77/100
/-- Positive deficit below one. -/
def first (s : ℝ) := max (1-s) 0
/-- Second penalty formed by stretching the deficit below the affine slope. -/
def second (s : ℝ) := max (β-stretch*max (β-s) 0) 0
/-- Clipped gain after subtracting the retained deficit price. -/
def cash (s : ℝ) := clipped s-Penalty.fee*deficit s

/-- The expansion factor is positive. -/
lemma stretch_pos : 0 < stretch := by norm_num [stretch]
/-- The return weight is positive. -/
lemma decay_pos : 0 < decay := by norm_num [decay,stretch]
/-- The return weight is strictly less than one. -/
lemma decay_lt : decay < 1 := by norm_num [decay,stretch]
/-- The immediate cubic coefficient is positive. -/
lemma spend_pos : 0 < spend := by norm_num [spend]

/-- Corrected gain at any admissible insertion rate. -/
def gainAt (μ : Insertion) (s : ℝ) := clipped s-μ.val/(2*θ)*deficit s

/-- Maximal deficit price, used for raw line reports. -/
def billFee := big/(2*θ)
def billCash (s : ℝ) := clipped s-billFee*deficit s
def billHigh (y : ℝ) := Penalty.mid y-billFee*(y-1+keep)^2

/-- It suffices to prove the scalar return at the largest insertion rate. -/
lemma min_gain (μ : Insertion) (s : ℝ) : billCash s ≤ gainAt μ s := by
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right μ.property.2 (by norm_num [θ]))
    (sq_nonneg _)) _

/-- The retained deficit price is positive. -/
lemma billFee_pos : 0 < billFee := by norm_num [billFee,big,θ]

/-- The first penalty is nonnegative. -/
lemma first_pos (x : ℝ) : 0 ≤ first x := le_max_right _ _
/-- The second penalty is nonnegative. -/
lemma second_pos (x : ℝ) : 0 ≤ second x := le_max_right _ _
/-- The second penalty is bounded by the affine slope. -/
lemma second_le (x : ℝ) : second x ≤ β :=
  max_le (sub_le_self _ (mul_nonneg stretch_pos.le (le_max_right _ _))) (by norm_num [β])

/-- Below one the cubic is the middle branch in the deficit coordinate. -/
lemma cubic_of_le (h : x ≤ 1) : cubic x = Penalty.mid (1-x) := by
  rw [cubic,excess,max_eq_right (sub_nonpos.mpr h),Penalty.mid]
  ring

/-- The unclipped corrected middle branch bounds the gain from below. -/
lemma billCash_low (h : x ≤ 1) : Penalty.mid (1-x)-billFee*deficit x ≤ billCash x := by
  rw [billCash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The corrected clipped gain at the highest price is nonnegative. -/
lemma billCash_pos (h : 0 ≤ x) : 0 ≤ billCash x := by
  rcases le_total keep x with g|g
  · simp only [billCash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-keep := by norm_num [keep]
  have e : 0 ≤ keep-x := by linarith
  have m : Penalty.mid (1-keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (billCash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show billFee*keep^2 ≤ Penalty.mid (1-keep) by
    norm_num [billFee,big,θ,keep,Penalty.mid,baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) billFee_pos.le

/-! Exact rational cubic comparisons in costreuse.tex eq:returnscalar,
with the retained deduction of costrest.tex. -/

/-- Cubic formula in the excess above one. -/
def negSide (v : ℝ) := baseFee+z*v^2/2-(1-z)*(v^3/3+v^3/(6*lam))

/-- Above one the cubic is the excess branch. -/
lemma cubic_of_ge (h : 1 ≤ x) : cubic x = negSide (x-1) := by
  rw [cubic,excess,max_eq_left (sub_nonneg.mpr h),negSide]
  ring

/-- Lower bound the corrected gain at zero. -/
lemma billCash_zero : billHigh 1 ≤ billCash 0 := by
  have e := billCash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,billHigh,max_eq_left (by norm_num [keep] : 0 ≤ keep)] using e

/-- Pay for the middle branch by the immediate cubic term and the discounted gain at zero. -/
lemma return_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*billCash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le))
  norm_num [Penalty.mid,billHigh,billFee,big,θ,z,baseFee,keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Pay for the excess branch near one by the discounted gain at zero. -/
lemma return_neg (h : 0 ≤ x) : negSide x ≤ decay*billCash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le)
  norm_num [negSide,lam,billHigh,Penalty.mid,billFee,big,θ,z,baseFee,keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]

/-- The cubic is nonpositive from 1.65 onward. -/
lemma return_far (h : 165/100 ≤ x) : cubic x ≤ 0 := by
  rw [cubic_of_ge (by linarith : 1 ≤ x)]
  norm_num [negSide,z,lam,baseFee]
  have e : 0 ≤ x-165/100 := by linarith
  linarith only [e,sq_nonneg (x-165/100),pow_nonneg e 3]

/-! costrest.tex. Two pieces where the second penalty varies
and the terminal cubic is still positive (sec:inspect). -/

/-- Affine branch of the second penalty before truncating at zero. -/
def turnAt (s : ℝ) := β-stretch*(β-s)

/-- Compare the excess cubic to the upper branch at the transformed argument. -/
lemma turn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ keep) :
    negSide (x-1) ≤ decay * billHigh (1-turnAt x) := by
  norm_num [turnAt,stretch,β,keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,billHigh,Penalty.mid,billFee,turnAt,lam,z,baseFee,big,
    θ,decay,stretch,β,keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]

/-- Compare the excess cubic to the middle branch at the transformed argument. -/
lemma turn_high (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * Penalty.mid (1-turnAt x) := by
  have r : 0 ≤ 165/100-x := by linarith only [h]
  norm_num [negSide,Penalty.mid,turnAt,lam,z,baseFee,decay,stretch,β]
  linarith only [r,sq_nonneg (x-157/100),mul_nonneg r (sq_nonneg (x-157/100))]

/-- Control the excess by the discounted corrected gain throughout the transition. -/
lemma turn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * billCash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (billCash_low e) decay_pos.le)
  rcases le_total (turnAt x) keep with g|g
  · refine (turn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),billHigh]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

/-! costreuse.tex eq:returnscalar in the penalty variable. -/

/-- The second penalty vanishes below its first breakpoint. -/
lemma second_zero (a : x ≤ 1) : second x = 0 := by
  have e : 0 ≤ β-x := by norm_num [β]; linarith
  rw [second,max_eq_left e,max_eq_right]
  norm_num [stretch,β]
  linarith only [a]

/-- Cover the cubic on the left using both the immediate and discounted terms. -/
lemma return_left (a : x ≤ 1) :
    cubic x ≤ spend*first x^3+decay*billCash (second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,first,max_eq_left e]
  exact return_pos e

/-- Cover the cubic on the right by the discounted term alone. -/
lemma return_right (a : 1 ≤ x) : cubic x ≤ decay * billCash (second x) := by
  rcases le_total (165/100) x with h|h
  · exact (return_far h).trans (mul_nonneg decay_pos.le (billCash_pos (second_pos x)))
  have e : 0 ≤ β-x := by norm_num [β]; linarith only [h]
  rw [cubic_of_ge a,second,max_eq_left e]
  change negSide (x-1) ≤ decay*billCash (max (turnAt x) 0)
  rcases le_total (turnAt x) 0 with c|c
  · rw [max_eq_right c]
    exact return_neg (sub_nonneg.mpr a)
  · rw [max_eq_left c]
    exact turn_cash c h

/-- The two terms together pay for the clipped cubic on the full range. -/
theorem raw_return (x : ℝ) :
    clipped x ≤ spend*first x^3+decay*billCash (second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (billCash_pos (second_pos x))))
  rcases le_total x 1 with h|h
  · exact return_left h
  · exact (return_right h).trans (le_add_of_nonneg_left p)

/-- The same return inequality applies at all the smaller rates. -/
theorem return_scalar (μ : Insertion) (x : ℝ) :
    clipped x ≤ spend*first x^3+decay*gainAt μ (second x) :=
  (raw_return x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (min_gain μ _) decay_pos.le))

/-! Recover the actual Penalty.retained reward at the initial penalty (sec:inspect). -/

/-- Width of the lower quadratic branch is positive. -/
lemma side_pos : 0 < sideFee := by norm_num [sideFee,z,lam]

/-- The lower branch is at most the base fee on its active interval. -/
lemma low_bound (a : -sideFee ≤ x) (h : x ≤ 0) : Penalty.low x ≤ baseFee := by
  have b : 0 ≤ 1+x/sideFee := by
    have r : -1 ≤ x/sideFee := (le_div_iff₀ side_pos).mpr (by simpa using a)
    linarith only [r]
  have e : 1+x/sideFee ≤ 1 := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h side_pos.le)
  rw [Penalty.low]
  exact mul_le_of_le_one_right (by norm_num [baseFee]) (by nlinarith)

/-- The excess branch covers the base fee near its starting point. -/
lemma neg_base (b : x ≤ sideFee) : baseFee ≤ negSide x := by
  norm_num [sideFee,lam,z] at b
  have e := mul_le_mul_of_nonneg_right b (sq_nonneg x)
  norm_num [negSide,z,lam]
  linarith only [e]

/-- Compare the retained penalty with corrected gain above the unit threshold. -/
lemma retained_right (a : 1 ≤ x) : Penalty.retained (1-x) ≤ cash x := by
  rw [Penalty.retained]
  split
  · exact (billCash_pos (by linarith : 0 ≤ x)).trans (min_gain ordinaryRate x)
  next h =>
    rw [if_pos (by linarith : 1-x ≤ 0)]
    refine (low_bound (by linarith) (by linarith)).trans ?_
    have m : keep ≤ x := by norm_num [keep]; linarith
    rw [cash,deficit,shortfall,max_eq_right (sub_nonpos.mpr m),clipped,cubic_of_ge a]
    norm_num
    exact Or.inl (neg_base (x := x-1) (by linarith))

/-- The corrected gain covers the retained penalty at the initial argument. -/
lemma retained_le (x : ℝ) : Penalty.retained (1-x) ≤ cash x := by
  rcases le_or_gt 1 x with e|e
  · exact retained_right e
  have u : Penalty.mid (1-x)-Penalty.fee*deficit x ≤ cash x := by
    rw [cash,clipped,cubic_of_le e.le]
    exact sub_le_sub_right (le_max_left _ _) _
  apply le_trans _ u
  rw [Penalty.retained,if_neg (by linarith [side_pos] : ¬1-x ≤ -sideFee),
    if_neg (by linarith : ¬1-x ≤ 0),deficit,shortfall]
  split
  · next g => rw [max_eq_right (by linarith : keep-x ≤ 0)]; norm_num
  · next g => rw [max_eq_left (by linarith : 0 ≤ keep-x),Penalty.high]; exact le_of_eq (by ring)

end Flow

end Grove
end MIPStar.GapFormal.ScalePrice
