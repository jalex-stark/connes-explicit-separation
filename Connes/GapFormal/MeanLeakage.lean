import Connes.GapFormal.GroveActive

/-! Dinur/paper/costgrove.tex, costenergy.tex eq:resenergy.
Compress on Bob before taking Alice's partial trace. -/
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

section
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

/-- Unnormalized marginal weighted by a remote effect. -/
def weightedState (Y : Op κ) := rect v * Yᵀ * (rect v)ᴴ

omit [DecidableEq ι] [DecidableEq κ] in
/-- A trace against the weighted reduced state equals the tensor pairing. -/
lemma weighted_trace (X : Op ι) (Y : Op κ) :
    tr (X*weightedState v Y) = pair v X Y := by
  change _ = ip (flat (rect v)) (flat (rect ((X ⊗ₖ Y) *ᵥ v)))
  rw [flat_dot,dot,rect_mul,rotate (rect v)ᴴ,weightedState]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Weighting the reduced state preserves operator order. -/
lemma weighted_mono {X Y : Op κ} (h : X ≤ Y) :
    weightedState v X ≤ weightedState v Y := by
  have h' := (sub_nonneg.mpr h).posSemidef.transpose.nonneg
  rw [transpose_sub,sub_nonneg] at h'
  exact pull_le h' _

/-- Alice's reduced density after weighting the other side by W. -/
def residual := weightedState v n.W

omit [DecidableEq ι] in
/-- The residual state is positive. -/
lemma residual_pos : 0 ≤ residual v n :=
  (n.W_pos.posSemidef.transpose.mul_mul_conjTranspose_same (rect v)).nonneg

omit [DecidableEq ι] in
/-- The residual state is bounded by the original density. -/
lemma residual_le : residual v n ≤ density v := by
  simpa only [weightedState,transpose_one,Matrix.mul_one,density,residual] using
    weighted_mono v n.W_le

/-- Mass of the residual state equals the opposite residual pairing. -/
lemma residual_mass : tr (residual v n) = pair v 1 n.W := by
  simpa only [Matrix.one_mul] using weighted_trace v (1:Op ι) n.W

omit [Fintype ι] [DecidableEq ι] in
/-- Factor the residual state using the square root of the opposite residual. -/
lemma residual_gram :
    let T := rect v * (root n.W_pos)ᵀ
    T*Tᴴ = residual v n := by
  dsimp only
  have e : (root n.W_pos)ᵀᴴ = (root n.W_pos)ᵀ :=
    by rw [transpose_conjTranspose,← conjTranspose_transpose,root_star]
  rw [conjTranspose_mul,e,← Matrix.mul_assoc,Matrix.mul_assoc (rect v),
    ← transpose_mul,root_sq]
  rfl

/-- Average the two residual masses to recover the mean residual. -/
theorem residual_average :
    (tr (residual v n) + tr (residual (reverse v) m))/2 = res₂ v m n := by
  rw [residual_mass,residual_mass,flip_pair,res₂,add_comm]

end

/-! Dinur/paper/costbatch.tex eq:mr and costweighted.tex eq:finalbatch.
Decrease both marginals before separating the survival charges. -/
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
open Fee Hash

/-- Weighting by the opposite residual can only reduce the average variance. -/
lemma vW_le : vW v M N m n ≤ vBar v e M N := by
  have a := pair_le_l v m.W_le (Player.primary_pos (S₂))
  have b := pair_le_r v (Player.primary_pos (S₁)) n.W_le
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [vBar,l,r,vW]
  linarith only [a,b]

/-- Recover the residual variance term from the two reduced states. -/
theorem input_average :
    (tr (V₁*residual v n) + tr (V₂*residual (reverse v) m))/2 = vW v M N m n := by
  rw [residual,residual,weighted_trace,weighted_trace,flip_pair,vW,add_comm]

/-- Evaluate an operator on the propagated residual state. -/
def post (X : Op ι) := tr (X*tau (S₁) (residual v n))

/-- Bound propagated residual leakage and variance by their full-state costs. -/
theorem post_le :
    post v M N n (lossOp (S₁)) + Fee.d*post v M N n V₁ ≤
      midM v (S₁) + Fee.d*midV v (S₁) := by
  unfold post midM midV
  rw [← spent_trace,← spent_trace]
  exact bound_right (residual_le v n) (D_pos _ _ (spent_pos _))

/-- Average propagated residual variance over the two orientations. -/
def postC := (post v M N n V₁ + post (reverse v) N M m V₂)/2

/-- Average propagated residual leakage over the two orientations. -/
def postM := (post v M N n (lossOp (S₁)) + post (reverse v) N M m (lossOp (S₂)))/2

/-- Decrease the marginals in the combined leakage and variance price. -/
theorem decrease :
    postM v M N m n + Fee.d*postC v M N m n + credit*vW v M N m n ≤
      mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N := by
  unfold postM postC mBar cBar
  linarith only [post_le v M N n,post_le (reverse v) N M m,
    mul_le_mul_of_nonneg_left (vW_le v M N m n) prices.2.2.le]

end

/-! Dinur/paper/costrest.tex and costbatch.tex. The positive
matrix lost when pinching before squaring (sec:inspect). -/
section
variable (P : Projectors A ι) (X : Op ι)

/-- Difference between pinching a square and squaring the pinching. -/
def defectOp := pinch P (X^2) - (pinch P X)^2

/-- Expand the square of a pinched operator into diagonal blocks. -/
lemma square_pinched :
    (pinch P X)^2 = ∑ a, P.E a * X * P.E a * X * P.E a := by
  rw [pow_two]
  conv_lhs => rhs; rw [pinch]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc,pinch_right]

/-- Express the difference as a sum of excursions outside each block. -/
lemma defect_eq :
    defectOp P X = ∑ a, P.E a * X * (1-P.E a) * X * P.E a := by
  rw [defectOp,square_pinched]
  simp only [pinch,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,← Matrix.mul_assoc,
    pow_two,sum_sub_distrib]

/-- The pinching defect is positive. -/
lemma defect_pos (h : Xᴴ = X) : 0 ≤ defectOp P X := by
  rw [defect_eq]
  refine sum_nonneg fun a _ => ?_
  have e := sand_nn (sub_nonneg.mpr (proj_le (orth P a))) (X * P.E a)
  simpa only [conjTranspose_mul,h,(orth P a).star,Matrix.mul_assoc] using e

/-- The defect is bounded by the pinched square. -/
lemma defect_le (h : Xᴴ = X) : defectOp P X ≤ pinch P (X^2) :=
  sub_le_self _ (Channel.sq_pos (by rw [pinch_star,h]))

/-- Pinching fixes its own defect operator. -/
lemma defect_pinched : pinch P (defectOp P X) = defectOp P X := by
  apply BridgeWalsh.proj_ext P
  intro i
  have c (Y : Op ι) : Commute (P.E i) (pinch P Y) :=
    (pinch_left P Y i).trans (pinch_right P Y i).symm
  have e : Commute (P.E i) (defectOp P X) :=
    (c (X^2)).sub_right ((c X).pow_right 2)
  rw [pinch_right,e.eq,Matrix.mul_assoc,(orth P i).sq]

end

/-! Dinur/paper/costbatch.tex eq:credit. Expand Q_L as a sum of
losses of squares, with the same second point in the two summands. -/
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (P : Projectors A ι)

/-- Pinching commutes with a finite matrix expectation. -/
lemma pinch_mix (p : Draw B) (Y : B → Op ι) :
    pinch P (mix p.w Y) = mix p.w (fun b => pinch P (Y b)) := by
  simp only [pinch,← m_left,← m_right,m_sum]

/-- Pinching preserves differences. -/
lemma pinch_sub (U V : Op ι) :
    pinch P (U-V) = pinch P U-pinch P V := by
  simp only [pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]

/-- Split the leakage into pinching defects and the pinched POVM deficit. -/
lemma leakage_eq (N : POVM B ι) :
    errorOp P N = (∑ b, defectOp P (N.E b)) + pinch P (1-∑ b, (N.E b)^2) := by
  rw [pinch_sub,pinch_one,← pinch_sum]
  simp only [errorOp,defectOp,sum_sub_distrib]
  abel

/-- Average the defects over both points and the first private line. -/
def leaked :=
  mix (Pts).w fun x => mix (Pts).w fun y => mix (S.lines x).w fun r =>
    ∑ b, defectOp (S.P x r) ((S.M y).E b)

/-- Mean pinching defect is positive. -/
lemma leaked_pos : 0 ≤ leaked S := by
  unfold leaked
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y =>
    mix_nn (S.lines x).pos _ fun r => sum_nonneg fun b _ => ?_
  exact defect_pos _ _ (mean_star _ _ _)

/-- Split the original loss into the mean defect and pinched primary variance. -/
theorem loss_split : lossOp S = leaked S + D S C₁ := by
  simp only [lossOp,leakage_eq,m_add,leaked,D]
  congr 1
  refine m_cong _ fun x => ?_
  rw [m_flip]
  refine m_cong _ fun r => ?_
  simp only [Channel.variance,primary,← pinch_mix,m_sub,m_const,pinch_sub,pinch_one]

/-- The loss also covers the defect plus the mean channel applied to variance. -/
theorem loss_lower : leaked S + L S C₁ ≤ lossOp S := by
  rw [loss_split]
  exact add_le_add le_rfl (compare_channels S _ (Player.primary_pos _))

end Grove
end MIPStar.GapFormal.ScalePrice
