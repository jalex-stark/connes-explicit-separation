import Connes.GapFormal.CompressedPair

/-! Dinur/paper/costdecode.tex. Interpret the predicted loss on
successful labels as the protocol event on the actual players (sec:label). -/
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

section
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ) (p : Option A → Point F → F)
  (m : Player (scan e M) (fun a => p (some a))) (n : Player (scan e N) (fun a => p (some a)))
local notation "Pts" => (Draw.uniform (Point F))

omit [Nonempty F] [DecidableEq ι] in
/-- Express failure of a scalar comparison as a sum over wrong outcomes. -/
lemma wrong_scalar (X : Op ι) (Q : Projectors B κ) (a : F) (g : B → F) :
    pair v X (1 - (HS.coarse Q g).E a) =
    ∑ j, if a ≠ g j then pair v X (Q.E j) else 0 := by
  simp only [pair_sub_r,HS.coarse,BridgeHybrid.group,BridgeHybrid.part]
  rw [← Q.sum,pair_sum_r,pair_sum_r,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases k : a = g j <;> simp [k,eq_comm,pair]

/-- Write one successful prediction test with the line measurement. -/
lemma predict_one (z : Point F) (w : Line F) :
    e.predictL N Option.isSome p m.measurement v z w =
    ∑ a, pair v (m.success a) (1-((scan e N).P z w).E (p (some a) z)) := by
  rw [Geometry.predictL,Fintype.sum_option]
  simp only [Stack.disagree,Option.isSome_none,Option.isSome_some,Bool.false_and,
    Bool.true_and,Bool.false_eq_true,if_false,sum_const_zero,zero_add,decide_eq_true_eq]
  exact sum_congr rfl fun a _ => (wrong_scalar v (m.success a) (N.line w)
    (p (some a) z) (e.scalar z)).symm

/-- Exchange the players in a prediction test. -/
lemma predict_flip (z : Point F) (w : Line F) :
    e.predictR M Option.isSome p n.measurement v z w =
    e.predictL M Option.isSome p n.measurement (reverse v) z w := by
  rw [Geometry.predictR,Geometry.predictL,sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  simp only [flip_pair,Stack.disagree,Bool.true_and,Bool.and_true,ne_comm]

/-- Average one oriented prediction test to obtain its disagreement cost. -/
lemma predict_mean :
    (Pts).E (fun z => (e.lines z).E (fun w =>
      e.predictL N Option.isSome p m.measurement v z w)) = badPred v m (scan e N) := by
  simp only [predict_one,Draw.sum,badPred]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [missLabel,prediction,← m_const (Pts) (1:Op κ),← m_sub,pair_mix_r]
  apply Draw.cong
  intro z
  let x := p (some a) z
  change _ = pair v (m.success a) (1 - mix (e.lines z).w (fun w =>
      ((scan e N).P z w).E x))
  conv_rhs => rw [← m_const (e.lines z) (1:Op κ),← m_sub,pair_mix_r]
  rfl

/-- The prediction loss of the protocol equals the mean prediction error. -/
theorem actual_loss :
    e.rawL M N Option.isSome p m.measurement n.measurement v = err₂ v m n := by
  simp only [Geometry.rawL,predict_flip,div_eq_mul_inv,Draw.scale',Draw.add,
    predict_mean,err₂,add_comm]

end

/-! Dinur/paper/costdecode.tex eq:cutoff. Transpose the centered
incidence estimate to average point data over an announced line. -/
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve

variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

section

/-- Point at a given parameter on a line in the chosen chart. -/
def point (w : Line F) (t : F) := c.symm (run w t)
/-- Average a scalar point function along a line. -/
def along (f : Point F → ℝ) (w : Line F) := (Par).E fun t => f (point c w t)

/-- A uniform line and parameter give a uniform point. -/
lemma points (f : Point F → ℝ) :
    (Lns).E (fun w => (Par).E (fun t => f (point c w t))) = (Pts).E f := by
  simpa only [point,Draw.const] using (through_E c (fun x _ => f x)).symm

/-- Point and line averaging are adjoint for the uniform laws. -/
lemma adjoint (f : Point F → ℝ) (g : Line F → ℝ) :
    (Pts).E (fun x => f x*atPoint c g x) = (Lns).E fun w => along c f w*g w := by
  simpa only [point,atPoint,along,Draw.scale,Draw.scale'] using
    through_E c (fun x w => f x*g w)

/-- Pointwise averaging of incident lines preserves the overall mean. -/
lemma passed (g : Line F → ℝ) : (Pts).E (atPoint c g) = (Lns).E g := by
  conv_rhs => rw [← marginal c,Draw.bind_E]
  rfl

/-- Express line mean variance by a point and incidence covariance. -/
lemma covariance (f : Point F → ℝ) :
    (Pts).E (fun x => f x*atPoint c (along c f) x) -
    (Pts).E f*(Pts).E (atPoint c (along c f)) = Moving.variance (Lns) (along c f) := by
  rw [adjoint,passed,Moving.variance,show (Lns).E (along c f) = (Pts).E f from points c f]
  simp only [pow_two]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Transfer the centered incidence bound to line averages. -/
theorem along_bound (f : Point F → ℝ) :
    Moving.variance (Lns) (along c f) ≤ W.s₀ * Moving.variance (Pts) f := by
  have s : 0 < W.s₀ := by norm_num [W.s₀]
  have e := Curve.young (Pts) f (atPoint c (along c f)) s
  rw [covariance] at e
  have k := mul_le_mul_of_nonneg_left (line_bound c q (along c f)) (inv_nonneg.mpr s.le)
  rw [← mul_assoc,inv_mul_cancel₀ s.ne',one_mul] at k
  linarith only [e,k,le_abs_self (Moving.variance (Lns) (along c f))]

end

/-! The sharp centered incidence
estimate for vector arrays, in terms of the within-line variance (sec:label). -/
section

/-- Mean vector along a line. -/
def meanLine (f : Point F → ι → ℂ) (w : Line F) := (Par).mean fun t => f (point c w t)

omit [Fintype ι] in
/-- The mean of line means is the uniform point mean. -/
lemma mean_line (f : Point F → ι → ℂ) : (Lns).mean (meanLine c f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [meanLine,(mean_coords ..).1]
    exact points c (fun x => (f x i).re)
  · simp only [meanLine,(mean_coords ..).2]
    exact points c (fun x => (f x i).im)

/-- Split point variance into between-line and within-line components. -/
lemma variance_split (f : Point F → ι → ℂ) :
    var (Pts) f = var (Lns) (meanLine c f) +
      (Lns).E (fun w => var (Par) (fun t => f (point c w t))) := by
  simp only [var,mean_line,Draw.sub,points c (fun x => N₂ (f x))]
  unfold meanLine
  abel

/-- Square root of the ratio in the centered incidence bound. -/
def ratio := √(W.s₀/(1-W.s₀))

/-- The incidence ratio is nonnegative. -/
lemma ratio_nn : 0 ≤ ratio := sqrt_nonneg _

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the scalar incidence bound to a vector array. -/
theorem vector_along (f : Point F → ι → ℂ) :
    var (Lns) (meanLine c f) ≤ W.s₀*var (Pts) f := by
  simp only [var_coords,Finset.mul_sum,mul_add,meanLine,(mean_coords ..).1,(mean_coords ..).2]
  exact sum_le_sum fun i _ => add_le_add
    (along_bound c q fun x => (f x i).re) (along_bound c q fun x => (f x i).im)

/-- Bound variation of line means by the mean within-line variance. -/
theorem centered_along (f : Point F → ι → ℂ) :
    √(var (Lns) (meanLine c f)) ≤
    ratio * √((Lns).E (fun w => var (Par) (fun t => f (point c w t)))) := by
  have a := vector_along c q f
  rw [variance_split c f] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [W.s₀])]
  linarith only [a]

end

/-! Dinur/paper/costgrove.tex eq:largeractive and costdecode.tex
eq:cutoff. Move a point function to a nearby incidence function. -/

/-- Moving a vector array changes its standard deviation by at most the root mean square distance. -/
lemma move_var (p : Draw A) (u v : A → ι → ℂ) :
    √(var p u) ≤ √(p.E fun z => N₂ (u z-v z)) + √(var p v) := by
  have h := p.lift_add (fun z => Stack.triangle (u z) (v z) (p.mean v))
    (fun z => sq_nonnegative _) (fun z => sq_nonnegative _)
  have a := sqrt_le_sqrt (var_at p u (p.mean v))
  have e : p.spread v (p.mean v) = var p v := by
    rw [p.spread_eq,ip_self,var]; ring
  rw [← e]
  exact a.trans h

variable (f : Point F → ι → ℂ) (Y : Line F → F → ι → ℂ)

/-- Mean squared distance of a point array from a line and parameter array. -/
def dist := (Lns).E (fun w => (Par).E (fun t => N₂ (f (point c w t)-Y w t)))
/-- Average variance over parameters within each line. -/
def within := (Lns).E (fun w => var (Par) (Y w))
/-- Variance across the parameter means of the lines. -/
def between := var (Lns) (fun w => (Par).mean (Y w))

/-- The mean squared distance is nonnegative. -/
lemma dist_nn : 0 ≤ dist c f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _
/-- The mean within-line variance is nonnegative. -/
lemma within_nn : 0 ≤ within Y := Draw.nn _ fun _ => var_nn _ _
/-- The between-line variance is nonnegative. -/
lemma between_nn : 0 ≤ between Y := var_nn _ _

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Control the line averages of a point function using a nearby array. -/
lemma point_motion :
    √(var (Lns) (meanLine c f)) ≤ ratio*(√(dist c f Y)+√(within Y)) := by
  refine (centered_along c q f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (point c w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

/-- Bound the variation of the nearby line means using incidence. -/
theorem line_motion :
    √(between Y) ≤ (1+ratio)*√(dist c f Y)+ratio*√(within Y) := by
  have g := move_var (Lns) (fun w => (Par).mean (Y w)) (meanLine c f)
  refine (g.trans (add_le_add (sqrt_le_sqrt (y:=dist c f Y) ?_)
    (point_motion c f Y q))).trans_eq (by ring)
  refine (Lns).mono fun w => ?_
  rw [Stack.flip_sub,meanLine,← mean_diff]
  exact Draw.jensen _ _

end Grove
end MIPStar.GapFormal.ScalePrice
