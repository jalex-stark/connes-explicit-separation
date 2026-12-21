import Connes.GapFormal.RawEdge

/-! costgrove.tex. Compare the between-line variation to deviation from point data (sec:grove). -/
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
open Real Decoder

section

omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

/-- Compare between-line and within-line variation for sampled point data. -/
lemma centered (f : Point F → ι → ℂ) :
    √(var (Lns) (s.along f)) ≤
      ratio * √((Lns).E (fun w => var (Par) (fun i => f (s.atPt w i)))) := by
  have a := (s.along_bound f).trans (mul_le_mul_of_nonneg_right
    (by norm_num [rep,W.s₀] : rep ≤ W.s₀) (var_nn _ _))
  have c : var (Pts) f = var (Lns) (s.along f) +
      (Lns).E (fun w => var (Par) (fun i => f (s.atPt w i))) := by
    simp only [var,s.along_mean,Draw.sub,s.mass (fun x => N₂ (f x))]
    unfold along
    abel
  rw [c] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [W.s₀])]
  linarith only [a]
variable (f : Point F → ι → ℂ) (Y : L → T → ι → ℂ)

/-- Mean squared distance from a point function to the sampled line array. -/
def distance := (Lns).E (fun w => (Par).E (fun t => N₂ (f (s.atPt w t)-Y w t)))
/-- Mean parameter variance within a line. -/
def linePart := (Lns).E (fun w => var (Par) (Y w))
/-- Between-line variance of the parameter means. -/
def meanPart := var (Lns) (fun w => (Par).mean (Y w))

/-- The array distance is nonnegative. -/
lemma dist_nn : 0 ≤ distance s f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _
/-- The within-line term is nonnegative. -/
lemma within_nn : 0 ≤ linePart Y := Draw.nn _ fun _ => var_nn _ _
/-- The between-line term is nonnegative. -/
lemma between_nn : 0 ≤ meanPart Y := var_nn _ _
/-- Control the variation of point averages using a nearby line array. -/
lemma point_motion :
    √(var (Lns) (s.along f)) ≤ ratio*(√(distance s f Y)+√(linePart Y)) := by
  refine (s.centered f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (s.atPt w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

/-- Bound the variation of the line means by their motion and internal variance. -/
theorem line_motion :
    √(meanPart Y) ≤ (1+ratio)*√(distance s f Y)+ratio*√(linePart Y) := by
  have g := move_var (Lns) (fun w => (Par).mean (Y w)) (s.along f)
  refine (g.trans (add_le_add (sqrt_le_sqrt (y:=distance s f Y) ?_)
    (point_motion s f Y))).trans_eq (by ring)
  refine (Lns).mono fun w => ?_
  rw [Stack.flip_sub,along,← mean_diff]
  exact Draw.jensen _ _

end Slots

end

/-! Mismatch and variance of all parameterized line gates (sec:grove). -/
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

section

/-- Raw parameter tests with the same uniform parameter law on every line. -/
structure Cloud (L T B ι : Type) [Fintype L] [Fintype T] [Nonempty T]
    [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : L → Gate T B ι err
  uniform : ∀ w, (gate w).p = (Draw.uniform T)

namespace Cloud
variable (d : Cloud L T B ι) (u v : ι → ℂ)

/-- Sampled response at each line and parameter. -/
def response (w : L) := (d.gate w).sampled u
/-- Average raw mismatch over the lines. -/
def cost := (Lns).E fun w => (d.gate w).bad u
/-- Mean matched vector on one raw line. -/
def meanHit (w : L) := (d.gate w).M *ᵥ u
/-- Average of the matched line means. -/
def overall := (Lns).mean (d.meanHit u)
/-- Between-line variance of the matched means. -/
def variation := var (Lns) (d.meanHit u)

/-- Average raw mismatch is nonnegative. -/
lemma nonneg : 0 ≤ d.cost u := (Lns).nn fun w => (d.gate w).bad_nn u

/-- Root average mismatch changes by at most the vector distance. -/
lemma triangle : √(d.cost u) ≤ √(d.cost v)+√(N₂ (u-v)) := by
  have err := (Lns).lift_add (fun w => (d.gate w).bad_move u v)
    (fun w => (d.gate w).bad_nn v) (fun _ => sq_nonnegative _)
  rwa [Draw.const] at err

omit [Nonempty L] in
/-- The parameter mean gives the matched line mean. -/
lemma avg (w : L) : (Par).mean (d.response u w) = d.meanHit u w :=
  (d.uniform w) ▸ (d.gate w).expected u

/-- Pay for internal variance using the raw match cutoff. -/
lemma inside : Slots.linePart (d.response u) ≤ err*d.cost u := by
  rw [cost,← Draw.scale,Slots.linePart]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

/-- Identify the between-line cost with variation of the matched means. -/
lemma outside : Slots.meanPart (d.response u) = d.variation u := by
  simp only [Slots.meanPart,avg,variation]
/-- Control line variation using nearby point data and raw mismatch. -/
lemma line_cost (s : Slots e L T) (f : Point F → ι → ℂ) :
    √(d.variation u) ≤ (1+ratio)*√(Slots.distance s f (d.response u)) +
      ratio*√err*√(d.cost u) := by
  rw [← d.outside,mul_assoc ratio]
  exact (s.line_motion f _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [← sqrt_mul err_pos.le]; exact sqrt_le_sqrt (d.inside u)) ratio_nn))
/-- Residual from the matched mean at a given line. -/
def residual (w : L) := v - d.meanHit u w
/-- Squared displacement from the overall matched mean. -/
def drift := N₂ (v-d.overall u)

/-- Use separate weights on the mean and centered residual pairings. -/
lemma weighted_inner :
    2*(Lns).E (fun w => ip (d.residual v v w) (d.residual u v w)) ≤
    d.cost v + d.drift u v + d.variation v + d.variation u/2 := by
  have g := Grove.Cloud.split_inner (Lns) (d.residual v v) (d.residual u v)
  unfold residual at g
  simp only [Grove.Cloud.var_sub,mean_diff,mean_const] at g
  refine g.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  refine Draw.mono _ fun w => ?_
  have t := Leakage.effect v (d.gate w).J_pos (d.gate w).J_le
  rw [Gate.J,sub_mulVec,one_mulVec] at t
  rw [Gate.bad,Gate.J,sub_mulVec,one_mulVec]
  exact t

/-- Bound active raw mismatch by displacement, both variations and a mixed term. -/
theorem active :
    d.cost v ≤ d.drift u v + d.variation v + d.variation u/2 +
      2*err*√(d.cost v)*√(d.cost u) := by
  have e := (Lns).mono fun w => (d.gate w).active u v err_pos.le
  have a := (Lns).cs (fun w => (d.gate w).bad_nn v) (fun w => (d.gate w).bad_nn u)
    (fun _ => le_rfl)
  have k := mul_le_mul_of_nonneg_left a err_pos.le
  have b := d.weighted_inner u v
  simp only [mul_assoc,Draw.add,Draw.scale,Gate.J,sub_mulVec,one_mulVec] at e
  unfold residual meanHit at b
  unfold cost at b ⊢
  linarith only [e,k,b]

end Cloud

end

/-! A decoded label agrees everywhere with one report on each line (sec:grove). -/
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}

/-- Require an exact raw report for the restriction of each label to each line. -/
structure Review (s : Slots e L T) (N : Instruments F κ) (f : A → Point F → F)
    (B : Type) [Fintype B] extends Probe s N B where
  exact_read : ∀ a w, ∃ b, ∀ i, read w i b = f a (s.atPt w i)

namespace Review
variable {N : Instruments F κ} (d : Review s N f B) (a : A)

omit [Fintype A] in
/-- An answer agrees with a label either everywhere or with small probability. -/
lemma rare (w : L) (b : B) :
    let r := Grove.rate (Par) (fun t => decide (d.read w t b = f a (s.atPt w t)))
    r ≤ err ∨ r = 1 := by
  obtain ⟨c,k⟩ := d.exact_read a w
  simp only [Grove.rate,← k,decide_eq_true_eq]
  by_cases h : b = c
  · right; simp only [h,if_true,Draw.const]
  exact Or.inl (d.collision w b c h)

/-- Build the raw parameter tests from the physical measurement. -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Review s N f B)
    (a : A) : Cloud L T B (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (d.Q w)
    hit t b := decide (d.read w t b = f a (s.atPt w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- Identify each parameter test with the corresponding lifted scalar effect. -/
lemma single (w : L) (t : T) :
    ((d.screen ι a).gate w).test t =
      (BR).op (((scan e N).P (s.atPt w t) (s.prompt w t)).E (f a (s.atPt w t))) := by
  rw [d.observed]
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Transfer a raw line average to the original point and prompt distribution. -/
lemma across (s : Slots e L T) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (s.atPt w t) (s.prompt w t)) =
    mix (Pts).w (fun z => mix (e.lines z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (s.incidence fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (s.incidence fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- The mean raw test is the lifted prediction effect. -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across s (G:=fun x w => ((scan e N).P x w).E (f a x))]
  rfl

omit [Fintype A] in
/-- Compute the overall sampled response by applying the prediction. -/
lemma response_mean :
    (d.screen ι a).overall v = (BR).op (prediction (scan e N) f a) *ᵥ v := by
  rw [← screen_mean d a,apply_mix]
  rfl

omit [Fintype A] in
/-- The mean raw cost equals the pairing with prediction failure. -/
lemma screen_cost :
    (d.screen ι a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι a).gate w).J) v v
  rw [show (d.screen ι a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = ip v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]

end Review

end

/-! Weighted active mass and its constant component (sec:grove). -/
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
  (M : Instruments F ι) (N : Instruments F κ)
  (d : Review s N f B) (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

section

/-- Raw mismatch against one weighted label. -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι a).cost (weight v (T a))

omit [Fintype A] in
/-- Weighted mismatch is nonnegative. -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v N d T a := Cloud.nonneg _ _

/-- Summing weighted mismatch for successful factors gives prediction error. -/
lemma actual_bad :
    ∑ a, miss v N d m.E a = badPred v m (scan e N) := by
  simp only [miss,Review.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Change from successful factors to label factors at the cost of root failure. -/
theorem active_transfer :
    √(∑ a, miss v N d m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v M N d m]
  exact ((Costs.root (miss_nn v N d m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v N d m.U)
    (fun a => Cloud.triangle _ _ _)
include d in
omit [Fintype A] in
/-- Identify the remote mean array with the raw response mean. -/
lemma remote_mean (X : Op ι) (a : A) :
    (Pts).mean (remoteArray v N e f X a) =
    (d.screen ι a).overall (weight v X) := by
  rw [Review.response_mean]
  unfold remoteArray Bat
  simp only [← apply_mix,Actor.mix_op]
  rfl

/-- Sum the mean displacements over the label alphabet. -/
def driftSum := ∑ a, (d.screen ι a).drift (weight v (m.U a)) (weight v (m.E a))

/-- Charge all mean displacements to the ordinary discrepancy. -/
lemma drift_bound : driftSum v M N d m ≤ gapCost v (S₁) (S₂) := by
  rw [← mean_gap]
  refine le_trans (b:=∑ a, (Pts).E fun x =>
    N₂ (weight (offset v (S₁) (S₂) x (f a x)) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [Cloud.drift,← local_mean,← remote_mean,← mean_diff]
    refine ((Pts).jensen _).trans_eq (Draw.cong _ fun x => ?_)
    rw [localArray,remoteArray,Bat,swap_weight,offset,sub_mulVec]
    simp only [weight,Matrix.mulVec_sub,Bat]
  · rw [← Draw.sum]
    exact Draw.mono _ fun x => drop m (offset v (S₁) (S₂) x) (fun a => f a x)

end

/-! Transfer active mass through a single raw-line reading (sec:grove). -/

/-- Distance between the raw sampled response and the weighted remote point values. -/
def remoteChange (T : A → Op ι) (a : A) :=
  Slots.distance s (remoteArray v N e f (T a) a) ((d.screen ι a).response (weight v (T a)))

omit [Fintype A] in
/-- The raw weighted distance is nonnegative. -/
lemma remote_nn (T : A → Op ι) (a : A) : 0 ≤ remoteChange v N d T a :=
  Slots.dist_nn _ _ _

omit [Fintype A] in
/-- Bound one label's distance by the remote variance with its local weight. -/
lemma remote_cap (T : A → Op ι) (a : A) :
    remoteChange v N d T a ≤ pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  let H := (BR).reader (S₂)
  let u := weight v (T a)
  have p := single_change H u (f a)
  have g : H.lines = e.lines := rfl
  rw [g,s.incidence (fun x w => changeAt H u x w (f a x))] at p
  have y : ip u (Channel.variance (primary H) *ᵥ u) =
      pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
    rw [← weighted_pair]
    unfold H
    rw [Actor.var_op]
    rfl
  refine (le_of_eq ?_).trans (p.trans_eq y)
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  unfold H changeAt
  rw [Actor.mean_op,Cloud.response,Gate.sampled,Review.single]
  rfl

/-- Keep the total local weight when adding the variance costs. -/
theorem remote_total (T : A → Op ι) :
    ∑ a, remoteChange v N d T a ≤
    pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  rw [pair_sum_l]
  exact sum_le_sum fun a _ => remote_cap v N d T a

/-- Variation of the raw line means under a chosen weight. -/
def moving (T : A → Op ι) (a : A) :=
  (d.screen ι a).variation (weight v (T a))

/-- Control the total raw variation by the changes and mismatch. -/
theorem moving_cost (T : A → Op ι) :
    √(∑ a, moving v N d T a) ≤
      (1+ratio)*√(pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂)))) +
      ratio*√err*√(∑ a, miss v N d T a) := by
  have r := ratio_nn
  have a := Costs.bound (remote_nn v N d T) (remote_total v N d T)
  have b := Costs.root (miss_nn v N d T)
  refine ((a.scale (by positivity : 0 ≤ 1+ratio)).plus
    (b.scale (by positivity : 0 ≤ ratio*√err))).cover (fun a => var_nn _ _) ?_
  exact fun a => Cloud.line_cost _ _ s _

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
