import Connes.GapFormal.StackDrop

/-! Dinur/paper/costgrove.tex eq:largeractive. The price of
replacing an individual sampled answer by its point mean is C. -/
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

section
variable [Nonempty F] (S : Scan F ι) (v : ι → ℂ)
local notation "Pts" => (Draw.uniform (Point F))

/-- Squared change from a sampled line effect to its point mean. -/
def changeAt (x : Point F) (w : Line F) (i : F) :=
  N₂ ((S.M x).E i *ᵥ v - (S.P x w).E i *ᵥ v)

omit [Nonempty F] in
/-- Compute the contribution to directional variance of a single letter. -/
lemma directional (x : Point F) (i : F) :
    (S.lines x).E (fun w => changeAt S v x w i) =
    ip v ((S.M x).E i *ᵥ v) - N₂ ((S.M x).E i *ᵥ v) := by
  have h : (S.lines x).mean (fun w => (S.P x w).E i *ᵥ v) = (S.M x).E i *ᵥ v :=
    (apply_mix (S.lines x) (fun w => (S.P x w).E i) v).symm
  simp only [changeAt,sq_sub,Draw.sub,Draw.add,Draw.const,Draw.scale,
    energy v (HS.orth _ _),← Draw.mean_ip,h,ip_self]
  ring

omit [Nonempty F] in
/-- Sum changes over letters at a fixed point. -/
lemma sum_change (x : Point F) :
    (S.lines x).E (fun w => ∑ i, changeAt S v x w i) =
    N₂ v - ip v ((∑ i, ((S.M x).E i)^2) *ᵥ v) := by
  simp only [Draw.sum,directional,sum_sub_distrib,← ip_sum_r,← sum_mulVec,
    (S.M x).sum_eq_one,one_mulVec,ip_self]
  rw [sum_mulVec,ip_sum_r]
  simp only [form_sq (mean_star S x _)]

/-- Averaging all changes yields the primary variance form. -/
theorem total_change :
    (Pts).E (fun x => (S.lines x).E (fun w => ∑ i, changeAt S v x w i)) =
      ip v (Channel.variance (primary S) *ᵥ v) := by
  simp only [sum_change,Draw.sub,Draw.const,Channel.variance,primary,sub_mulVec,
    one_mulVec,ip_sub_r,ip_self,m_ip]

/-- Any one predicted letter per point costs at most the full primary variance. -/
theorem single_change (f : Point F → F) :
    (Pts).E (fun x => (S.lines x).E (fun w => changeAt S v x w (f x))) ≤
      ip v (Channel.variance (primary S) *ᵥ v) := by
  rw [← total_change]
  exact Draw.mono _ fun x => Draw.mono _ fun w =>
    single_le_sum (f:=changeAt S v x w) (fun _ _ => sq_nonnegative _) (mem_univ _)

end

/-! The constant part
of the error is bounded by the discrepancy between the two mean readouts. -/
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

section

/-- Weight the local prediction array by the square root of a label effect. -/
def localArray (a : A) (x : Point F) :=
  weight (Aat (κ:=κ) (S₁) x (f a x) *ᵥ v) (m.U a)

/-- Apply the remote point prediction to a weighted vector. -/
def remoteArray (e : Geometry F) (f : A → Point F → F) (X : Op ι) (a : A) (z : Point F) :=
  Bat (ι:=ι) (scan e N) z (f a z) *ᵥ weight v X

/-- The mean local array gives the success weight by slackness. -/
lemma local_mean (a : A) :
    (Pts).mean (localArray v M m a) = weight v (m.E a) := by
  unfold localArray weight Aat
  simp only [mulVec_mulVec,← map_mul,← apply_mix,Actor.mix_op,m_left]
  rw [← m.U_mean]
  rfl

include d in
omit [Fintype A] in
/-- The mean remote array equals the overall response of the parameter tests. -/
lemma remote_mean (X : Op ι) (a : A) :
    (Pts).mean (remoteArray v N e f X a) =
    (d.screen ι N a).overall (weight v X) := by
  rw [Design.response_mean]
  unfold remoteArray Bat
  simp only [← apply_mix,Actor.mix_op]
  rfl

/-- Sum the squared mean displacements over all labels. -/
def driftSum := ∑ a, (d.screen ι N a).drift (weight v (m.U a)) (weight v (m.E a))

/-- Bound the total displacement by the discrepancy of the two mean readouts. -/
lemma drift_bound : driftSum v d M N m ≤ gapCost v (S₁) (S₂) := by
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

/-! Use the opposite
factor C on each stacked vector and keep the corresponding local effect. -/

/-- Distance from the weighted remote point array to the sampled response. -/
def remoteChange (T : A → Op ι) (a : A) :=
  dist (fun w t => remoteArray v N e f (T a) a (point c w t))
    ((d.screen ι N a).response (weight v (T a)))

omit [Fintype A] in
/-- Each remote squared distance is nonnegative. -/
lemma remote_nn (T : A → Op ι) (a : A) : 0 ≤ remoteChange v d N T a :=
  dist_nn _ _

omit [Fintype A] in
/-- Control a single weighted distance using the opposite variance. -/
lemma remote_cap (T : A → Op ι) (a : A) :
    remoteChange v d N T a ≤ pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  let H := (BR).reader (S₂)
  let u := weight v (T a)
  have p := single_change H u (f a)
  have g : H.lines = through c := d.lines
  rw [g,through_E c (fun x w => changeAt H u x w (f a x))] at p
  have y : ip u (Channel.variance (primary H) *ᵥ u) =
      pair v (Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
    rw [← weighted_pair]
    unfold H
    rw [Actor.var_op]
    rfl
  refine (le_of_eq ?_).trans (p.trans_eq y)
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  unfold H changeAt
  rw [Actor.mean_op,Cloud.response,Gate.sampled,Design.single]
  rfl

/-- Sum weighted distances while retaining the Gram weight on the local side. -/
theorem remote_total (T : A → Op ι) :
    ∑ a, remoteChange v d N T a ≤
    pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂))) := by
  rw [pair_sum_l]
  exact sum_le_sum fun a _ => remote_cap v d N T a

/-- Variation of the remote line means for one weighted label. -/
def moving (T : A → Op ι) (a : A) :=
  (d.screen ι N a).variation (weight v (T a))

/-- Bound stacked variation using remote changes and mismatch. -/
theorem moving_cost [CharP F 2] (q : Fintype.card F = 2^18) (T : A → Op ι) :
    √(∑ a, moving v d N T a) ≤
      (1+ratio)*√(pair v (∑ a, Bridge.gram (T a)) (Channel.variance (primary (S₂)))) +
      ratio*√h*√(∑ a, miss v d N T a) := by
  have r := ratio_nn
  have a := Costs.bound (remote_nn v d N T) (remote_total v d N T)
  have b := Costs.root (miss_nn v d N T)
  refine ((a.scale (by positivity : 0 ≤ 1+ratio)).plus
    (b.scale (by positivity : 0 ≤ ratio*√h))).cover (fun a => var_nn _ _) ?_
  exact fun a => Cloud.line_cost _ _ h_pos.le _
    (centered_along c q (remoteArray v N e f (T a) a))

end

/-! Coefficients for
combining the two stacks, with exact algebraic square roots. -/
section
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Product of the centered incidence ratio and the root cutoff. -/
def edge := ratio*√h
/-- Cutoff coefficient from the two exclusive branches. -/
def cutoffA := h + edge
/-- Cutoff coefficient after completing the active square. -/
def cutoffB := h + √(h^2 + 3/2*edge^2)

/-- The incidence correction is nonnegative. -/
lemma edge_nn : 0 ≤ edge := mul_nonneg ratio_nn (sqrt_nonneg _)
/-- The active cutoff is nonnegative. -/
lemma B_nn : 0 ≤ cutoffB := add_nonneg h_pos.le (sqrt_nonneg _)
/-- Bound the squared incidence multiplier rationally. -/
lemma ratio_cap : (1+ratio)^2 ≤ 102/100 := by
  have k : ratio ≤ 81/10000 := by rw [ratio,sqrt_le_iff]; norm_num [W.s₀]
  nlinarith [ratio_nn]

/-- Compare the exclusive coefficient with the chosen line cutoff. -/
theorem cutoff_cap : cutoffA ≤ W.cutoff := by
  rw [cutoffA,edge,ratio,← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),
    ← le_sub_iff_add_le',sqrt_le_iff]
  norm_num [h,W.s₀,W.cutoff]

/-- Combine two square roots with weight one half on the second term. -/
lemma root_split {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √a+√b/2 ≤ √(3/2)*√(a+b/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2),sq_sqrt (by positivity)]
  nlinarith only [sq_sqrt ha,sq_sqrt hb,sq_nonneg (√a-√b)]

/-- Charge the two variation bounds together to the retained weight. -/
lemma stacked {δ : ℝ} (e : 0 ≤ δ) {x y a b n D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ D)
    (ex : √x ≤ (1+ratio)*√a+δ*D) (ey : √y ≤ (1+ratio)*√b+δ*D)
    (hu : 51/100*(b/2+a) ≤ n) :
    x+y/2 ≤ (√(2*n)+√(3/2)*δ*D)^2 := by
  have r := ratio_nn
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

/-! Complete the
square in L−hD before averaging the two orientations. -/

/-- Solve the active quadratic bound by completing a square. -/
lemma square_active {τ δ : ℝ} (hp : 0 < τ) (ep : 0 ≤ δ)
    {l n D g : ℝ} (p : 0 ≤ l) (a : 0 ≤ n) (b : 0 ≤ D) (c : 0 ≤ g)
    (e : l ≤ g+(√(2*n)+√(3/2)*δ*D)^2+2*τ*√l*D) :
    √l ≤ √(g + 2*n) + (τ + √(τ^2 + 3/2*δ^2))*D := by
  let t := √(τ^2+3/2*δ^2)
  have ht : 0 ≤ t := sqrt_nonneg _
  have y : √(3/2)*δ ≤ t := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by norm_num)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have f := mul_le_mul (sqrt_le_sqrt (le_add_of_nonneg_left c : 2*n ≤ g+2*n)) y
    (by positivity) (sqrt_nonneg _)
  suffices r : √l - τ*D ≤ √(g+2*n)+t*D by
    unfold t at r
    linarith only [r]
  apply le_of_sq_le_sq _ (by positivity)
  unfold t
  rw [sub_sq,sq_sqrt p,add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,
    sq_sqrt (by positivity)]
  rw [add_sq,sq_sqrt (by positivity),mul_pow,mul_pow,sq_sqrt (by norm_num)] at e
  unfold t at f
  linarith only [e,mul_le_mul_of_nonneg_right f b]

/-- Apply the triangle inequality to a root mean square over two orientations. -/
lemma root_two {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √(((√a+√b)^2+(√c+√d)^2)/2) ≤ √((a+c)/2) + √((b+d)/2) := by
  have e : √a*√b+√c*√d ≤ √(a+c)*√(b+d) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),add_sq,mul_pow,mul_pow,
      sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]
    have y := sq_nonneg (√a*√d-√c*√b)
    rw [sub_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd] at y
    linarith only [y]
  rw [sqrt_div (by positivity : 0 ≤ (√a+√b)^2+(√c+√d)^2),
    sqrt_div (by positivity : 0 ≤ a+c),sqrt_div (by positivity : 0 ≤ b+d),← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  rw [sqrt_le_iff,add_sq,add_sq,add_sq,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd,
    sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith⟩

end

/-! Sum the label
inequality before using Cauchy and keeping S+P/2 in the price. -/
section
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Sum the active inequalities over labels before using Cauchy–Schwarz. -/
theorem all_active :
    loss ≤ gapCost v (S₁) (S₂) + (∑ a, moving v d N m.E a) +
      (∑ a, moving v d N m.U a)/2 + 2*h*√loss*fullD := by
  have g := sum_le_sum (s:=univ) fun a _ =>
    (d.screen ι N a).active (weight v (m.U a)) (weight v (m.E a)) h_pos.le
  simp only [sum_add_distrib,← Finset.sum_div, mul_assoc,← Finset.mul_sum] at g
  have p := sum_sqrt_mul_sqrt_le univ (miss_nn v d N m.E) (miss_nn v d N m.U)
  have k := p.trans (mul_le_mul_of_nonneg_left (transfer v d M N m) (sqrt_nonneg _))
  have l := mul_le_mul_of_nonneg_left k (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h_pos.le)
  rw [← actual_bad v d M N m] at l ⊢
  have b := drift_bound v d M N m
  unfold miss moving driftSum at *
  linarith only [b,l,g]

/-- Total variation over labels is nonnegative. -/
lemma move_nn (T : A → Op ι) : 0 ≤ ∑ a, moving v d N T a :=
  sum_nonneg fun _ _ => var_nn _ _

/-- The retained effect pays for success and half the total label effect. -/
lemma retained_pair :
    51/100*(pair v m.P V₂/2 + pair v m.good V₂) ≤ pair v m.N V₂ := by
  have p := pair_le_l v m.retained (Player.primary_pos (S₂))
  rw [pair_smul_l,pair_add_left,pair_smul_l] at p
  linarith only [p]

/-- Bound the two stacked variations using the retained pairing. -/
theorem moved [CharP F 2] (q : Fintype.card F = 2^18) :
    (∑ a, moving v d N m.E a) + (∑ a, moving v d N m.U a)/2 ≤
      (√(2*pair v m.N V₂)+√(3/2)*edge*fullD)^2 := by
  have a := moving_cost v d N q m.E
  have b := moving_cost v d N q m.U
  simp only [Player.gram_E,actual_bad] at a
  simp only [Player.gram_U,m.sumT] at b
  have p := Player.primary_pos (S₂)
  refine stacked edge_nn (move_nn ..) (move_nn ..) (pair_nn v m.good_pos p)
    (pair_nn v m.P_pos p) (by positivity) ?_ ?_ (retained_pair v M N m)
  · exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sqrt_nonneg _)) edge_nn))
  · exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (transfer v d M N m) edge_nn))

end

/-! Combine two
orientations by quadratic means, including vanishing costs. -/
section
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Combine the two oriented estimates and collect the error term on the left (eq:largeractive). -/
lemma combine_two {l r a b x y c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (e : √l ≤ √a+c*(√l+√x)) (f : √r ≤ √b+c*(√r+√y)) :
    (1-c)*√((l+r)/2) ≤ √((a+b)/2)+c*√((x+y)/2) := by
  have g : √((l+r)/2) ≤
      √(((√a+c*(√l+√x))^2+(√b+c*(√r+√y))^2)/2) := by
    apply sqrt_le_sqrt
    exact div_le_div_of_nonneg_right (add_le_add
      ((sqrt_le_iff.mp e).2) ((sqrt_le_iff.mp f).2)) (by norm_num)
  have t := root_two ha (sq_nonneg (c*(√l+√x))) hb (sq_nonneg (c*(√r+√y)))
  rw [sqrt_sq (by positivity),sqrt_sq (by positivity),mul_pow,mul_pow c,
    ← mul_add, mul_div_assoc, sqrt_mul (sq_nonneg c),sqrt_sq hc] at t
  have p := (g.trans t).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (root_two hl hx hr hy) hc))
  linarith only [p]

end

/-! Dinur/paper/costgrove.tex eq:largeractive, first alternative.
The useful squared input is twice the P loss minus twice v_W. -/
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "loss" => (badPred v m (S₂))
local notation "fullD" => (√loss + √(pair v m.failure 1))

/-- Discrepancy plus twice the retained pairing with opposite variance. -/
def work := gapCost v (S₁) (S₂) + 2*pair v m.N V₂

/-- Mean residual pairing with opposite variance. -/
def vW := (pair v m.W V₂ + pair v V₁ n.W)/2

/-- Point discrepancy is nonnegative. -/
lemma gap_nn : 0 ≤ gapCost v (S₁) (S₂) := ip_pos (meanGap_pos _ _) _
/-- The retained variance budget is nonnegative. -/
lemma work_nn : 0 ≤ work v M N m := by
  exact add_nonneg (gap_nn ..) (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The mean residual pairing is nonnegative. -/
lemma vW_nn : 0 ≤ vW v M N m n :=
  div_nonneg (add_nonneg (pair_nn v m.W_pos (Player.primary_pos _))
    (pair_nn v (Player.primary_pos _) n.W_pos)) (by norm_num)

/-- Express the averaged budget as twice the point loss minus the residual term. -/
lemma active_split :
    (work v M N m + work (reverse v) N M n)/2 = 2*e.rawP M N v - 2*vW v M N m n := by
  have a := discrepancy v e M N
  have b := discrepancy (reverse v) e N M
  rw [turnP,show reverse (reverse v) = v from rfl] at b
  have l : inputV v (S₁) = pair v V₁ 1 := (left_form v V₁).symm
  have r : inputV (reverse v) (S₂) = pair v 1 V₂ := (right_form v V₂).symm
  rw [l,r] at a b
  rw [work,work,vW,Player.W,Player.W,pair_sub_l,pair_sub_r,flip_pair]
  linarith only [a,b]

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q d

/-- Active estimate for one orientation. -/
theorem one_active :
    √loss ≤ √(work v M N m) + cutoffB*fullD := by
  refine square_active h_pos edge_nn (bad_pos ..) (pair_nn v m.N_pos (Player.primary_pos _))
    (by positivity) (gap_nn v M N) ?_
  linarith only [all_active v d M N m,moved v d M N m q]

/-- Active estimate after combining both player orientations. -/
theorem larger_active :
    (1-cutoffB)*√(err₂ v m n) ≤
      √(2*e.rawP M N v-2*vW v M N m n) + cutoffB*√(fail₂ v m n) := by
  have g := combine_two (work_nn v M N m) (work_nn (reverse v) N M n)
    (bad_pos ..) (bad_pos ..) (pair_nn v m.failure_pos zero_le_one)
    (pair_nn (reverse v) n.failure_pos zero_le_one) B_nn
    (one_active v d M N m q) (one_active (reverse v) d N M n q)
  rw [active_split,flip_pair] at g
  exact g

end Grove
end MIPStar.GapFormal.ScalePrice
