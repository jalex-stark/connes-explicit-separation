import Connes.GapFormal.FlowPair
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! costreuse.tex, the retained second square in eq:returnflow. -/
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

section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

section
open Ramp

variable {K : Op ι}
local notation "P₁" => (priceOp S K)

/-- Move the price identity into a trace pairing. -/
lemma price_pair (S : Scan F ι) (K Y : Op ι) :
    tr (K*Y) = f₀*tr (priceOp S K*Y) - lam/2*tr (priceOp S K*L S Y) := by
  conv_lhs => rw [← price_identity S K]
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,tr_sub,tr_smul,tr_smul,L_trace]

include k in
/-- Use the optimizer equation to retain the second price term. -/
theorem Choice.price (a : 0 ≤ T) (g : 0 < u₀) (h : 0 ≤ K) :
    tr (K*(B*B)) + u₀*tr (P₁*B) ≤ tr (P₁*((β • (1:Op ι)-T)*(B*B))) := by
  have p := price_pos S h
  have l := bound_right (gamma_lower S B V) p
  rw [k.star,Matrix.mul_sub,tr_sub] at l
  have e := k.pair a g p
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,tr_sub,tr_sub] at e
  rw [price_pair S K,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul,f₀]
  linarith only [e,mul_le_mul_of_nonneg_left l lam_pos.le]

end

/-! costreuse.tex eq:returnflow. Local cubic charge with the positive-part correction. -/
open Penalty

/-- Offset cubic in the penalty eigenvalue s. -/
def cubic (s : ℝ) := baseFee + z*(1-s)^2/2 + (1-z)*((1-s)^3/3-excess s^3/(6*lam))

/-- Negative derivative of the offset cubic. -/
def toll (s : ℝ) := z*(1-s) + (1-z)*((1-s)^2+excess s^2/(2*lam))

/-- Positive part of the cubic reward. -/
def clipped (s : ℝ) := max (cubic s) 0
/-- Retain the derivative charge only where the cubic is nonnegative. -/
def demand (s : ℝ) := if 0 ≤ cubic s then toll s else 0

/-- Express the spectral derivative charge using the squared excess. -/
lemma toll_eq (a : 0 ≤ T) :
    fc a toll = z • (1-T) + (1-z) •
      ((1-T)*(1-T) + (1/(2*lam)) • (fc a excess * fc a excess)) := by
  have e : toll = z • (1-id : ℝ → ℝ) + (1-z) •
      ((1-id)*(1-id) + (1/(2*lam)) • (excess*excess)) := by
    funext s
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
      smul_eq_mul,id_eq,toll]
    ring
  rw [e,map_add,map_smul,map_smul,map_add,map_mul,map_smul,map_mul,map_sub,map_one,fc_id]

include k in
/-- Test the optimizer equation with the cubic weight. -/
lemma Choice.cubic_pair (a : 0 ≤ T) (g : 0 < u₀) :
    tr ((1-T)*(1-T)*(B*B)) + tr (fc a excess * fc a excess * (B*B))/(2*lam) ≤
      tr ((1-T)*(B*B)) - lam/2*tr (T*(B*B - D S (B*B))) := by
  have e := k.pair a g a
  rw [Matrix.sub_mul 1 T (1-T),Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc T,tr_sub]
  have c := k.excess_bound a g
  have p := mul_nonneg g.le (positive_pair a k.pos)
  norm_num [lam] at e c p ⊢
  linarith only [e,c,p]

include k in
/-- Bound the local cubic charge including the cost above one. -/
theorem Choice.cubic (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a toll * (B*B)) ≤ tr ((1-T)*(B*B)) -
      (1-z)*lam/2*tr (T*(B*B-D S (B*B))) := by
  simp only [toll_eq,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  have e := k.cubic_pair a g
  norm_num [lam,z] at e ⊢
  linarith only [e]

end

/-! costreuse.tex. Continuous spectral trace functionals on the positive cone.
Agreement with the finite spectral calculus used for the insertion identities (sec:reuse). -/
open Penalty

/-- Positive shortfall below the retained threshold. -/
def shortfall (s : ℝ) := max (keep-s) 0
/-- Square of the retained shortfall. -/
def deficit (s : ℝ) := shortfall s ^ 2

/-- The clipped cubic is continuous. -/
lemma clipped_cont : Continuous clipped := by
  unfold clipped cubic excess
  fun_prop

/-- The squared shortfall is continuous. -/
lemma deficit_cont : Continuous deficit := by
  unfold deficit shortfall
  fun_prop

/-- Trace of a continuous functional calculus expression. -/
def spectral (f : ℝ → ℝ) (X : Op ι) := tr (cfc f X)

/-- Identify the continuous and finite spectral trace evaluations. -/
lemma spectral_eq {X : Op ι} (h : 0 ≤ X) (f : ℝ → ℝ) :
    spectral f X = tr (fc h f) := by
  rw [spectral,h.posSemidef.isHermitian.cfc_eq]
  rfl

/-- Continuity of spectral traces along a continuous Hermitian family. -/
lemma spectral_cont {D : Set (Op ι)} {f : ℝ → ℝ} (h : Continuous f)
    {G : Op ι → Op ι} (g : ContinuousOn G D) (p : ∀ X ∈ D, 0 ≤ G X) :
    ContinuousOn (fun X => spectral f (G X)) D := by
  letI : CStarAlgebra (Op ι) := {}
  have k : ContinuousOn (fun X => cfc f (G X)) D :=
    g.cfc_of_mem_nhdsSet (s := Set.univ) f Filter.univ_mem
      (fun X e => (p X e).posSemidef.isHermitian) h.continuousOn
  exact cont_trace.comp_continuousOn k

end Flow
end

/-! costreuse.tex and costrest.tex. Quadratic remainders with knots.
These estimates hold across all spectral crossings (sec:reuse). -/
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open Penalty

variable {x y r : ℝ}

/-- Bound the remainder of the cubed excess on a bounded interval. -/
lemma excess_cube (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    excess y ^ 3 ≤ excess x ^ 3 + 3 * excess x ^ 2 * (y-x) + 3*r*(y-x)^2 := by
  unfold excess
  rcases le_total (x-1) 0 with hx|hx <;> rcases le_total (y-1) 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    linarith only [mul_nonneg p (sq_nonneg (y-x))]
  · rw [max_eq_right hx,max_eq_left hy]
    have c : (y-1)*(y-1)^2 ≤ r*(y-x)^2 := by gcongr <;> linarith
    linarith only [c,mul_nonneg p (sq_nonneg (y-x))]
  · rw [max_eq_left hx,max_eq_right hy]
    have c : (x-1)*(x-1)*(x-y) ≤ r*(x-y)*(x-y) := by gcongr <;> linarith
    linarith only [c,pow_nonneg hx 3]
  · rw [max_eq_left hx,max_eq_left hy]
    linarith only [mul_nonneg (show 0 ≤ 3*r-y-2*x+3 by linarith) (sq_nonneg (y-x))]

/-- Obtain a one-sided quadratic remainder for the cubic reward. -/
lemma cubic_lower (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    cubic x - toll x*(y-x) - r*(y-x)^2 ≤ cubic y := by
  have e := excess_cube p a b
  have m := mul_nonneg (show 0 ≤ 3*r-y-2*x by linarith) (sq_nonneg (y-x))
  unfold cubic toll
  norm_num [z,lam]
  linarith only [m,e,sq_nonneg (y-x),mul_nonneg p (sq_nonneg (y-x))]

/-- Extend the lower comparison across zeros of the clipped cubic. -/
lemma clipped_lower (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    clipped x - demand x*(y-x) - r*(y-x)^2 ≤ clipped y := by
  rw [clipped,demand]
  split
  · next h => rw [max_eq_left h]; exact (cubic_lower p a b).trans (le_max_left _ _)
  · next h =>
      rw [max_eq_right (le_of_not_ge h),zero_mul,sub_zero]
      exact (sub_le_self _ (mul_nonneg p (sq_nonneg _))).trans (le_max_right _ _)

/-! Scalar deficit and truncated derivative comparisons, costrest.tex (sec:inspect). -/

/-- The truncated derivative charge is bounded by the full charge. -/
lemma demand_le (x : ℝ) : demand x ≤ toll x := by
  unfold demand
  split
  · exact le_rfl
  next h =>
    rcases le_or_gt x 1 with e|e
    · exfalso
      apply h
      rw [cubic,excess,max_eq_right (sub_nonpos.mpr e)]
      norm_num [baseFee,z]
      have f := sub_nonneg.mpr e
      positivity
    have m : 0 ≤ 3*cubic x + (x-1)*toll x := by
      simp only [cubic,toll,excess,max_eq_left (sub_nonneg.mpr e.le)]
      norm_num [z,lam,baseFee]
      linarith only [sq_nonneg (x-1)]
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr e)
    linarith only [m,h]

/-- The threshold shortfall is nonnegative. -/
lemma shortfall_nn (x : ℝ) : 0 ≤ shortfall x := le_max_right _ _

/-- Upper quadratic bound for the squared shortfall at a new point. -/
lemma deficit_upper (x y : ℝ) :
    deficit y ≤ deficit x - 2*shortfall x*(y-x) + (y-x)^2 := by
  simp only [deficit,shortfall]
  rcases le_total (keep-x) 0 with hx|hx <;> rcases le_total (keep-y) 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    linarith only [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy]
    linarith only [mul_nonneg (show 0 ≤ x-keep by linarith)
      (show 0 ≤ x+keep-2*y by linarith)]
  · rw [max_eq_left hx,max_eq_right hy]
    linarith only [sq_nonneg (keep-y)]
  · rw [max_eq_left hx,max_eq_left hy]
    exact le_of_eq (by ring)

/-- Tangent lower bound for the squared shortfall. -/
lemma deficit_lower (x y : ℝ) :
    deficit x - 2*shortfall x*(y-x) ≤ deficit y := by
  simp only [deficit,shortfall]
  rcases le_total (keep-x) 0 with hx|hx
  · rw [max_eq_right hx]
    linarith only [sq_nonneg (max (keep-y) 0)]
  rw [max_eq_left hx]
  linarith only [sq_nonneg (max (keep-y) 0 - (keep-x)),
    mul_le_mul_of_nonneg_right (le_max_left (keep-y) 0) hx]

end Flow

end Grove
end MIPStar.GapFormal.ScalePrice
