import Connes.GapFormal.HarmonicLocal

/-! costblock.tex eq:blockloss, convexity of the preserved term. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- The preserved correlation is convex under averaging Hermitian inputs. -/
lemma preserved_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    tr (mix p.w T * L S (mix p.w T)) ≤ p.E (fun i => tr (T i * L S (T i))) := by
  simp only [L_pair]
  rw [Draw.flip p]
  refine (Pts).mono fun x => ?_
  rw [Draw.sum]
  refine sum_le_sum fun j _ => ?_
  let M := (S.M x).E j
  have a := mean_pos S x j
  have e := sub_nonneg.mp (mpos p (fun i => sandwich a (T i)))
  have w : mix p.w (fun i => sandwich a (T i)) = sandwich a (mix p.w T) := by
    simp only [sandwich,m_left,m_right]
  rw [w,sand_sq a (m_herm p T g)] at e
  have v (Z : Op ι) : tr (M*Z*M*Z) = tr (Z*M*Z*M) := by
    rw [cycle]; simp only [Matrix.mul_assoc]
  change tr (M*_*M*_) ≤ _ at e
  simp only [sand_sq a (g _)] at e
  simpa only [M,show ∀ Z, tr ((S.M x).E j*Z*(S.M x).E j*Z) =
    tr (Z*(S.M x).E j*Z*(S.M x).E j) from v] using e

/-- Control average loss by variance plus the loss of the mean. -/
lemma loss_mix (p : Draw A) (T : A → Op ι) (g : ∀ i, (T i)ᴴ = T i) :
    p.E (fun i => loss S (T i)) ≤ varM p T + loss S (mix p.w T) := by
  simp only [loss,Draw.sub,varM]
  linarith only [preserved_mix S p T g]

/-- The full loss is an average of the conditional mismatch costs. -/
lemma loss_eq {U : Op ι} (s : Uᴴ = U) :
    loss S U = (Pts).E (fun x => localCost (S.lines x) (S.P x) U) := by
  simp only [loss,L_pair,local_trace _ _ s,Draw.sub,Draw.const,Scan.M]

end

/-! costblock.tex, conditional and unconditional second moments (sec:flow). -/
section
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

/-- Conditional J_x in the finite realization of the embedding. -/
def barycenter (u : ℝ) := mix p.w (fun j => sample Q h (T j) u)
/-- Conditional variance of the embedded samples. -/
def scatter (u : ℝ) := varM p (fun j => sample Q h (T j) u)
/-- Conditional mismatch of the mean image. -/
def gapCost (u : ℝ) := localCost p T (barycenter Q h p T u)

/-- The mean image is positive. -/
lemma bary_nn (u : ℝ) : 0 ≤ barycenter Q h p T u :=
  mix_nn p.pos _ fun _ => sample_pos Q h _ u

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Conditional mean of the images at each point. -/
def atX (u : ℝ) (x : Point F) := barycenter Q h (S.lines x) (S.P x) u
/-- Overall mean of the images. -/
def center (u : ℝ) := mix (Pts).w (atX Q h S u)
/-- Mean conditional variance within points. -/
def intra (u : ℝ) := (Pts).E fun x => scatter Q h (S.lines x) (S.P x) u
/-- Variation of the conditional means between points. -/
def variety (u : ℝ) := varM (Pts) (atX Q h S u)
/-- Mean mismatch evaluated at the individual point means. -/
def selfCost (u : ℝ) := (Pts).E fun x => gapCost Q h (S.lines x) (S.P x) u
/-- Loss evaluated at the overall mean image. -/
def budget (u : ℝ) := loss S (center Q h S u)

/-- The within-point variance is nonnegative. -/
lemma intra_nn (u : ℝ) : 0 ≤ intra Q h S u := (Pts).nn fun _ => mpos _ _
/-- The between-point variance is nonnegative. -/
lemma variety_nn (u : ℝ) : 0 ≤ variety Q h S u := mpos _ _
/-- The local mismatch average is nonnegative. -/
lemma self_nn' (u : ℝ) : 0 ≤ selfCost Q h S u := (Pts).nn fun _ => local_nn _ _ _
/-- The overall mean image is positive. -/
lemma center_nn (u : ℝ) : 0 ≤ center Q h S u := mix_nn (Pts).pos _ fun _ => bary_nn _ _ _ _ _

/-- Bound root loss at the overall mean by local mismatch and movement. -/
lemma budget_cap (u : ℝ) :
    √(budget Q h S u) ≤ √(selfCost Q h S u) + √(variety Q h S u) := by
  rw [budget,loss_eq S (center_nn Q h S u).posSemidef.isHermitian.eq,variety,← Block.centered]
  exact (Pts).lift_add (fun x => local_move (S.lines x) (S.P x)
    (atX Q h S u x) (center Q h S u)) (fun _ => local_nn _ _ _) (fun _ => sqF_nn _)

end

/-! costblock.tex eq:blockloss, splitting around the global mean. -/
section
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
open Real

/-- Apply the root mean square triangle inequality to weighted quadrature. -/
lemma lift_avg {f g r : ℝ → ℝ} (l : ∀ u, √(r u) ≤ √(f u)+√(g u))
    (p : ∀ u, 0 ≤ f u) (q : ∀ u, 0 ≤ g u) :
    √(Q.avg r) ≤ √(Q.avg f) + √(Q.avg g) := by
  apply sum_triangle (fun j => mul_nonneg (Q.pos j) (p (Q.node j)))
    (fun j => mul_nonneg (Q.pos j) (q (Q.node j)))
  intro j
  rw [sqrt_mul (Q.pos j),sqrt_mul (Q.pos j),← mul_add,mul_pow,sq_sqrt (Q.pos j)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mp (l _)).2 (Q.pos j)

/-- Control integrated loss at the overall mean using the between-point variation. -/
theorem move_cap :
    √(Q.avg (budget Q h S)) ≤ √(Q.avg (selfCost Q h S)) + √(Q.avg (variety Q h S)) :=
  lift_avg Q (budget_cap Q h S) (self_nn' Q h S) (variety_nn Q h S)

/-- Split the mean prompt loss at a fixed parameter into three costs. -/
lemma cost_point (u : ℝ) :
    Flow.readings S (fun P => loss S (sample Q h P u)) ≤
      intra Q h S u + variety Q h S u + budget Q h S u := by
  have e := (Pts).mono fun x => loss_mix S (S.lines x) (fun l => sample Q h (S.P x l) u)
    (fun l => (sample_pos Q h _ u).posSemidef.isHermitian.eq)
  rw [Draw.add] at e
  rw [add_assoc]
  exact e.trans (add_le_add le_rfl (loss_mix S (Pts) (atX Q h S u)
    (fun x => (bary_nn Q h (S.lines x) (S.P x) u).posSemidef.isHermitian.eq)))

/-- Bound total integrated loss by the two variances and loss at the overall mean. -/
theorem cost_bound :
    average Q h S ≤ Q.avg (intra Q h S) + Q.avg (variety Q h S) + Q.avg (budget Q h S) := by
  have e := Grid.mono Q.toGrid (cost_point Q h S)
  simp only [Flow.readings,Grid.add,Grid.draw] at e
  exact e

end

/-! costblock.tex, variation between points by incidence (sec:flow). -/
open Real Curve

variable (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

section

/-- Embedded image array on incident point and line pairs. -/
def observed (u : ℝ) (x : Point F) (w : Line F) := sample Q h (S.P x w) u

variable (l : S.lines = through c)
include l

/-- Identify the prompt change with between-point variance. -/
lemma change_eq (u : ℝ) : Prompt.change c (observed Q h S u) = variety Q h S u := by
  unfold variety atX barycenter
  rw [l]
  rfl

/-- Identify conditional point loss with within-point variance. -/
lemma points_eq (u : ℝ) : Prompt.pointLoss c (observed Q h S u) = intra Q h S u := by
  simp only [intra,l]
  rfl

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the integrated incidence estimate to the image array. -/
lemma overall :
    √(Q.avg (variety Q h S)) ≤
      √(Q.avg (fun u => Prompt.lineLoss c (observed Q h S u))) +
      √(W.s₀ * (Q.avg (variety Q h S) + Q.avg (intra Q h S))) := by
  have g := lift_avg Q (fun u => Prompt.motion c (observed Q h S u) q)
    (fun _ => Prompt.lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (Prompt.change_nn _ _) (Prompt.points_nn _ _)))
  simpa only [change_eq Q h S c l,points_eq Q h S c l,Grid.mul,Grid.add] using g

end

/-! costblock.tex. Two parameters of one prompt, with the factor two from eq:embed. -/
variable [DecidableEq F] (e₀ : Geometry F) (N : Instruments F ι)
local notation "S₁" => (scan e₀ N)

omit [Field F] [DecidableEq F] in
/-- Bound integrated line variance using the harmonic embedding and rare collisions. -/
lemma line_bound' [DecidableEq B] (C : Projectors A ι)
    (p : Draw F) (f : F → A → B) (r : HS.Collision p f Grove.h)
    (k : ∀ i j, Link (pinch_pos (HS.coarse C (f i)) h)
      (pinch_pos (HS.coarse C (f j)) h) Q) :
    Q.avg (fun u => varM p (fun i => sample Q h (HS.coarse C (f i)) u)) ≤
      2*(Grove.h * p.E (fun i => sqF (off (HS.coarse C (f i)) H))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Prompt.fixed_bound C p f H r) (by norm_num))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← Grid.mul,← two_draws p (Prompt.fixed C f H),← Draw.scale]
  simp_rw [← two_draws p (fun i => sample Q h (HS.coarse C (f i)) _),Grid.draw]
  refine p.mono fun i => ?_
  rw [← Draw.scale]
  refine p.mono fun j => ?_
  simpa only [Matrix.mul_one,Matrix.one_mul] using lipschitz _ _ Q (k i j) 1

variable (l : e₀.lines = through c) (r : Prompt.Rare c e₀) (k : Book Q h (scan e₀ N))
include l r k

/-- Charge the line variance to twice the collision fraction times the energy. -/
lemma line_energy :
    Q.avg (fun u => Prompt.lineLoss c (observed Q h S₁ u)) ≤ 2*(Grove.h * energy S₁ H) := by
  rw [energy_off S₁ h.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale,← Draw.scale]
  unfold Prompt.lineLoss
  rw [Grid.draw]
  apply (Lns).mono
  intro w
  let f t := e₀.scalar (point c w t)
  exact line_bound' Q h (N.line w) (Par) f (r w) fun i j =>
    k.pair (point c w i) w (point c w j) w

/-- Control variation between points by energy and within-point variance. -/
theorem motion [CharP F 2] (q : Fintype.card F = 2^18) :
    √(Q.avg (variety Q h S₁)) ≤ √(2*(Grove.h * energy S₁ H)) +
      √(W.s₀ * (Q.avg (variety Q h S₁) + Q.avg (intra Q h S₁))) :=
  (overall Q h S₁ c l q).trans (add_le_add
    (sqrt_le_sqrt (line_energy Q h c e₀ N l r k)) le_rfl)

end

/-! From a common retained part to the diagonal terms (sec:flow). -/
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

section

include a in
/-- Preserved correlation increases with the positive input. -/
lemma retained (w : X ≤ Y) {M : Op ι} (m : Mᴴ = M) :
    tr (X*M*X*M) ≤ tr (Y*M*Y*M) := by
  have u := bound_left w (self_nn a m)
  have v := bound_right (sandwich_le w m) (a.trans w)
  simp only [Matrix.mul_assoc] at u v ⊢
  exact u.trans v

include a in
/-- Lower bound the retained correlation by mass less twice the missed cost. -/
lemma retained_lb {M : Op ι} (m : Mᴴ = M) :
    sqF X - 2*tr ((1-M)*X^2) ≤ tr (X*M*X*M) := by
  have p := sqF_nn (sandwich a (1-M))
  rw [sand_sq a (by rw [conjTranspose_sub,conjTranspose_one,m])] at p
  rw [sq_trace a,pow_two]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,tr_sub] at p ⊢
  rw [cycle X M X,rotate _ M] at p
  simp only [Matrix.mul_assoc] at p ⊢
  linarith only [p]

/-- Cost of missing the proposed retained effects. -/
def missed (Z : F → Op ι) := ∑ i, tr ((1-(M₀).E i)*(Z i)^2)

include a in
/-- Bound mismatch by the unretained squared mass and both missed contributions. -/
lemma mismatch_lb (Z : F → Op ι) (hz : ∀ i, 0 ≤ Z i) (gz : ∀ i, Z i ≤ X) :
    localCost p T X ≤ sqF X - (∑ i, sqF (Z i)) + 2*missed p T Z := by
  rw [local_trace p T a.posSemidef.isHermitian.eq,missed]
  have r := sum_le_sum (s:=univ) fun i _ =>
    (retained_lb (hz i) ((M₀).posSemidef i).isHermitian.eq).trans
      (retained (hz i) (gz i) ((M₀).posSemidef i).isHermitian.eq)
  rw [sum_sub_distrib,← Finset.mul_sum] at r
  linarith only [r]

end

/-! Retain the label when taking conditional variances (sec:flow). -/

/-- T_a, D₁ and R₁ at one point and one quadrature node. -/
def kept (u : ℝ) (i : F) := mix p.w (fun j => slice Q h (T j) i u)
/-- Sum of the variances of the individual label blocks. -/
def stackVar (u : ℝ) := ∑ i, varM p (fun j => slice Q h (T j) i u)
/-- Mismatch cost of the retained mean blocks. -/
def side (u : ℝ) := missed p T (kept Q h p T u)

/-- Each retained block mean is positive. -/
lemma kept_nn (u : ℝ) (i : F) : 0 ≤ kept Q h p T u i :=
  mix_nn p.pos _ fun j => slice_pos Q h (T j) i u

/-- The retained means sum to the full mean. -/
lemma kept_sum (u : ℝ) : ∑ i, kept Q h p T u i = barycenter Q h p T u := by
  simp only [kept,← m_sum,sum_slice,barycenter]

/-- The full mean dominates each retained block. -/
lemma kept_le (u : ℝ) (i : F) : kept Q h p T u i ≤ barycenter Q h p T u := by
  rw [← kept_sum]
  exact single_le_sum (f:=kept Q h p T u) (fun _ _ => kept_nn Q h p T u _) (mem_univ _)

/-- Compare the sum of label variances to the full variance. -/
lemma stack_eq (u : ℝ) : stackVar Q h p T u =
    scatter Q h p T u + (sqF (barycenter Q h p T u) - ∑ i, sqF (kept Q h p T u i)) := by
  have s (j : A) : ∑ i, sqF (slice Q h (T j) i u) = sqF (sample Q h (T j) u) := by
    simp only [slice_eq,resolve_r]
  simp only [stackVar,varM,sum_sub_distrib,← Draw.sum,s,scatter,barycenter,kept]
  abel

/-- Keeping labels can only increase the total variance. -/
theorem scatter_le (u : ℝ) : scatter Q h p T u ≤ stackVar Q h p T u := by
  rw [stack_eq]
  apply le_add_of_nonneg_right
  apply sub_nonneg.mpr
  refine (sum_le_sum (s:=univ) (g:=fun i => tr (kept Q h p T u i*barycenter Q h p T u))
    fun i _ => ?_).trans_eq ?_
  · rw [sqF,dot,(kept_nn Q h p T u i).posSemidef.isHermitian.eq]
    exact bound_right (kept_le Q h p T u i) (kept_nn Q h p T u i)
  · rw [← tr_sum,← Matrix.sum_mul,kept_sum,sq_trace (bary_nn Q h p T u),pow_two]

/-- Pay for both variance and local mismatch using the label variances and missed costs. -/
theorem combined_cap (u : ℝ) :
    scatter Q h p T u + gapCost Q h p T u ≤ stackVar Q h p T u + 2*side Q h p T u := by
  rw [stack_eq,add_assoc]
  exact add_le_add le_rfl (mismatch_lb (bary_nn Q h p T u) p T _
    (kept_nn Q h p T u) (kept_le Q h p T u))

/-! Two bounds by the same directional end energy (sec:flow). -/

/-- Express the missed cost as mean squared mass outside the corresponding outcome. -/
lemma miss_eq (Z : F → Op ι) (g : ∀ i, (Z i)ᴴ = Z i) :
    missed p T Z = p.E (fun j => ∑ i, sqF (Z i*(1-(T j).E i))) := by
  have v (i : F) (j : A) : sqF (Z i*(1-(T j).E i)) =
      tr ((1-(T j).E i)*(Z i)^2) := by
    have o := orth_complement (orth (T j) i)
    rw [hs_right _ (g i),o.star,o.sq]
  simp only [missed,Leakage.avg,Draw.sum,v,← mixed_trace,m_right,m_sub,m_const]

/-- Average discarded block mass for two independent directions. -/
def border (u : ℝ) := p.E fun j => p.E fun l =>
  ∑ i, sqF (slice Q h (T l) i u*(1-(T j).E i))

/-- Bound mismatch of the retained means by average discarded mass. -/
lemma side_le (u : ℝ) : side Q h p T u ≤ border Q h p T u := by
  rw [side,miss_eq p T _ (fun i => (kept_nn Q h p T u i).posSemidef.isHermitian.eq)]
  refine p.mono fun j => ?_
  rw [Draw.sum]
  refine sum_le_sum fun i _ => ?_
  rw [kept,← m_right]
  exact sub_nonneg.mp (mpos p _)

/-- Each block image is dominated by the whole image. -/
lemma slice_le (P : Projectors F ι) (u : ℝ) (i : F) :
    slice Q h P i u ≤ sample Q h P u := by
  rw [slice_eq]
  exact part_le (sample_pos Q h P u) (orth P i) (sample_comm Q h P i u)

/-- Twice the discarded mass bounds local mismatch of the mean. -/
lemma gap_le (u : ℝ) : gapCost Q h p T u ≤ 2*border Q h p T u := by
  refine (local_mix p T p (fun j => sample Q h (T j) u)).trans ?_
  rw [border,p.flip p,← Draw.scale]
  refine p.mono fun l => ?_
  have g := mismatch_lb (sample_pos Q h (T l) u) p T (fun i => slice Q h (T l) i u)
    (fun i => slice_pos Q h (T l) i u) (slice_le Q h (T l) u)
  rw [miss_eq p T _ (fun i => (slice_pos Q h (T l) i u).posSemidef.isHermitian.eq)] at g
  simpa only [slice_eq,resolve_r,sub_self,zero_add] using g

end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
