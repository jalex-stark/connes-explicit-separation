import Connes.GapFormal.BlockOffCost

/-! costblock.tex and costramp.tex. The independent-prompt full
discrepancy equals twice the primary variance (sec:flow). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}
variable {H : Op ι} (h : 0 ≤ H) (p : Draw A) (T : A → Projectors F ι)

section

/-- Mean change cost over independent prompts. -/
def avgfull (H : Op ι) := p.E fun i => p.E fun j => full H (T i) (T j)

/-- Expand the mean change by subtracting the squared means. -/
lemma avgfull_eq (H : Op ι) : avgfull p T H =
    2*(sqF H - ∑ a, sqF (H*(Leakage.avg p T).E a)) := by
  have e (a : F) : p.E (fun i => p.E (fun j => delta H ((T i).E a) ((T j).E a))) =
      2*varM p (fun i => H*(T i).E a) := by
    simp only [delta,Matrix.mul_sub,two_draws]
  simp_rw [avgfull,full,Draw.sum,e,varM,m_left]
  rw [← Finset.mul_sum,sum_sub_distrib,← p.sum]
  simp only [resolve_r,Draw.const,Leakage.avg]

/-- Write the squared product norm as a trace of the two squares. -/
lemma square_mean (g : Hᴴ = H) {U : Op ι} (u : Uᴴ = U) :
    sqF (H*U) = tr (U^2*H^2) := by
  rw [sqF,dot,conjTranspose_mul,g,u,← Matrix.mul_assoc,rotate _ U,pow_two,pow_two]
  simp only [Matrix.mul_assoc]

include h in
/-- Identify average change with twice the primary variance trace. -/
lemma avgfull_var : avgfull p T H =
    2*tr ((1-∑ a, (Leakage.avg p T).E a ^ 2)*H^2) := by
  rw [avgfull_eq,Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.sum_mul,tr_sum]
  have k : sqF H = tr (H^2) := by rw [sqF,dot,h.posSemidef.isHermitian.eq,pow_two]
  have g (a : F) := ((Leakage.avg p T).posSemidef a).isHermitian.eq
  simp_rw [k,square_mean h.posSemidef.isHermitian.eq (g _)]

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

include h in
/-- Average the independent prompt identity over points. -/
lemma delta_average :
    (Pts).E (fun x => avgfull (S.lines x) (S.P x) H) = 2*tr (C₁*H^2) := by
  simp only [avgfull_var h,Channel.variance,Matrix.sub_mul,tr_sub,← m_right,
    mixed_trace,Draw.scale,Draw.sub,Draw.const,primary,Scan.M]

end

/-! costscaleprice.tex joint cost. Conditional variance estimates (sec:scaleprice). -/

/-- Variance of the cutoff conditional on the point. -/
def cond (u : ℝ) := varM p (fun i => test h (T i) u)

/-- Expected integrated separation is twice the integrated conditional variance. -/
lemma sep_mean : p.E (fun i => p.E (fun j => sep h (T i) (T j) Q)) =
    2 * Q.normInt (cond h p T) := by
  unfold sep cond
  simp_rw [← Grid.norm_draw,two_draws,Grid.norm_mul]

include h in
/-- Average discarded cost is at most twice average change. -/
lemma lost_cap : avglost p T H ≤ 2*avgfull p T H := by
  simp only [avglost,avgfull,← Draw.scale]
  exact p.mono fun i => p.mono fun j => lost_le h (T i) (T j)

variable (k : ∀ i j, Paired (pinch_pos (T i) h) (pinch_pos (T j) h) Q)
include k

/-- Apply the blended estimate to the integrated conditional variance. -/
lemma cond_bound : Q.normInt (cond h p T) ≤ blend*avgfull p T H := by
  have g := p.mono fun i => p.mono fun j => rampdist h (T i) (T j) (k i j)
  simp only [sep_mean,Draw.scale] at g
  unfold avgfull
  linarith only [g]

/-- Retain the discarded cost deduction in the variance estimate. -/
lemma cond_lost :
    2*Q.normInt (cond h p T) ≤ 2*avgfull p T H - (1-1/t)*avglost p T H := by
  have g := p.mono fun i => p.mono fun j => rampends h (T i) (T j) (k i j)
  simp only [sep_mean,Draw.sub,Draw.scale] at g
  exact g

end Block
end Grove
end

/-! costscaleprice.tex. Aggregate simultaneous bounds over points (sec:scaleprice). -/
section
set_option maxHeartbeats 230000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Twice the directional variance trace. -/
def D₀ (H : Op ι) := 2*tr (C₁*H^2)
/-- Average discarded cost over all points. -/
def A₀ (H : Op ι) := (Pts).E fun x => avglost (S.lines x) (S.P x) H

/-- Mean conditional variance of the cutoffs. -/
def withinPt (u : ℝ) := (Pts).E fun x => cond h (S.lines x) (S.P x) u
/-- Variance of cutoff means between points. -/
def betweenPt (u : ℝ) := varM (Pts) fun x => atPoint S h x u
/-- Mean pinching energy evaluated at the separate point means. -/
def atEnergy (u : ℝ) := (Pts).E fun x => (S.lines x).E fun l =>
  sqF (off (S.P x l) (atPoint S h x u))

/-- The average discarded cost is nonnegative. -/
lemma A_pos (H : Op ι) : 0 ≤ A₀ S H := by
  unfold A₀ avglost lost ends
  exact (Pts).nn fun x => (S.lines x).nn fun _ => (S.lines x).nn fun _ =>
    sum_nonneg fun _ _ => add_nonneg (sqF_nn _) (sqF_nn _)

include h in
/-- The directional variance trace is nonnegative. -/
lemma D_pos : 0 ≤ D₀ S H := mul_nonneg (by norm_num) (var_pos S h)

include h in
/-- Bound the discarded cost by twice the directional budget. -/
lemma A_cap : A₀ S H ≤ 2*D₀ S H := by
  have e := (Pts).mono fun x => lost_cap h (S.lines x) (S.P x)
  rw [Draw.scale,delta_average h S] at e
  exact e

end Block
end Grove
end

section
set_option maxHeartbeats 270000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (fit : Fits Q (Ramp.spectra S h))

include fit

omit [Field F] in
/-- The common rule pairs any two sampled spectra. -/
lemma paired_scan (x : Point F) (l : Line F) (y : Point F) (w : Line F) :
    Paired (pinch_pos (S.P x l) h) (pinch_pos (S.P y w) h) Q :=
  ⟨test_fits S h fit x l,test_fits S h fit y w,fun i j => fit.joint (x,l,i) (y,w,j)⟩

/-- Bound the within-point variance by the blended directional budget. -/
lemma within_cap : Q.normInt (withinPt S h) ≤ blend * D₀ S H := by
  have e := (Pts).mono fun x => cond_bound h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  rw [Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Retain the discarded cost in the within-point variance estimate. -/
lemma within_end : 2*Q.normInt (withinPt S h) ≤ 2*D₀ S H - (1-1/t)*A₀ S H := by
  have e := (Pts).mono fun x => cond_lost h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  simp only [Draw.sub,Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Bound the energy at the point means by the discarded cost. -/
lemma point_energy : Q.normInt (atEnergy S h) ≤ A₀ S H/t := by
  unfold atEnergy atPoint bary
  rw [Grid.norm_draw]
  refine ((Pts).mono fun x => off_cost h (S.lines x) (S.P x)
    (test_fits S h fit x)).trans_eq ?_
  simp only [A₀,div_eq_mul_inv,Draw.scale']

end Block
end Grove
end

/-! costscaleprice.tex, joint cost at t=74/5 (sec:scaleprice). -/
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Block
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}

section
open Real

/-- Combine the discarded cost and the two within-point bounds linearly. -/
lemma linear_combined {A D U : ℝ} (a : A ≤ 2*D)
    (l : 2*U ≤ 2*D-(1-1/t)*A) :
    ce*(A/t) + cv*U ≤ combined*D := by
  have e := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr Bill.joint)
  have f := mul_le_mul_of_nonneg_left l cv_pos.le
  simp only [Bill.combined,t] at e f ⊢
  linarith only [e,f]

/-- Bound the energy after shifting the point means. -/
lemma energy_cap {A B D V : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (a : A ≤ 2*D)
    (l : √V ≤ √(A/t)+B) :
    V ≤ A/t + 2*√(2/t)*√D*B+B^2 := by
  have r : 0 < t := by norm_num [t]
  have g : √(A/t) ≤ √(2/t)*√D := by
    rw [← sqrt_mul (by positivity),div_mul_eq_mul_div]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_right a r.le)
  refine (sqrt_le_iff.mp l).2.trans ?_
  rw [add_sq,sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right g q]

/-- Collect the weighted energy and variance with their common motion error. -/
lemma joint_scalar {A B D U V W : ℝ} (p : 0 ≤ A) (q : 0 ≤ B) (a : A ≤ 2*D)
    (l : √V ≤ √(A/t)+B) (s : W ≤ B^2)
    (r : 2*U ≤ 2*D-(1-1/t)*A) :
    ce*V + cv*(U+W) ≤ combined*D + 2*ce*√(2/t)*√D*B + (ce+cv)*B^2 := by
  have m := mul_le_mul_of_nonneg_left (energy_cap p q a l) ce_pos.le
  have n := mul_le_mul_of_nonneg_left s cv_pos.le
  linarith only [linear_combined a r,m,n]

end

/-! Change the point mean to the global mean only
in the energy term (sec:scaleprice). -/
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
open Real

section

/-- The between-point variance is nonnegative. -/
lemma between_nn (u : ℝ) : 0 ≤ betweenPt S h u := mpos _ _
/-- The energy of the point means is nonnegative. -/
lemma at_nn (u : ℝ) : 0 ≤ atEnergy S h u := Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _
/-- The within-point variance is nonnegative. -/
lemma within_nn (u : ℝ) : 0 ≤ withinPt S h u := Draw.nn _ fun _ => mpos _ _

omit [Field F] in
/-- The mean cutoff at each point is positive. -/
lemma at_pos (x : Point F) (u : ℝ) : 0 ≤ atPoint S h x u :=
  mix_nn (S.lines x).pos _ fun _ => cut_nn _ u

/-- The full mean cutoff is positive. -/
lemma total_pos (u : ℝ) : 0 ≤ Ramp.total S h u :=
  mix_nn (Pts).pos _ fun x => at_pos S h x u

omit [Field F] in
/-- Moving a matrix increases root off-diagonal energy by at most the distance. -/
lemma shift (P : Projectors F ι) (U V : Op ι) :
    √(sqF (off P V)) ≤ √(sqF (off P U)) + √(sqF (U-V)) := by
  have l : sqF (off P (U-V)) ≤ sqF (U-V) := by
    rw [off_sq]; exact sub_le_self _ (sqF_nn _)
  have e := Stack.vector_add (HS.flat (off P U)) (HS.flat (-(off P (U-V))))
  have v : HS.flat (off P U) + HS.flat (-(off P (U-V))) = HS.flat (off P V) := by
    change HS.flat (off P U-off P (U-V)) = HS.flat (off P V)
    rw [off,off,pinch_sub,off]
    congr 1
    abel
  rw [v,flat_sq,flat_sq,flat_sq,neg_sq] at e
  exact (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans
    (add_le_add le_rfl (sqrt_le_sqrt l))

/-- Pass from one point mean to the full mean in its conditional energy. -/
lemma shift_point (u : ℝ) (x : Point F) :
    √((S.lines x).E (fun l => sqF (off (S.P x l) (Ramp.total S h u)))) ≤
    √((S.lines x).E (fun l => sqF (off (S.P x l) (atPoint S h x u)))) +
      √(sqF (atPoint S h x u-Ramp.total S h u)) := by
  simpa only [Draw.const] using (S.lines x).lift_add
    (fun l => shift (S.P x l) (atPoint S h x u) (Ramp.total S h u))
    (fun _ => sqF_nn _) (fun _ => sqF_nn _)

/-- Pay for changing all point means by the between-point variance. -/
lemma shift_total (u : ℝ) :
    √(energy S (Ramp.total S h u)) ≤ √(atEnergy S h u) + √(betweenPt S h u) := by
  rw [energy_off S (total_pos S h u).posSemidef.isHermitian.eq,betweenPt,← centered]
  exact (Pts).lift_add (shift_point S h u) (fun _ => Draw.nn _ fun _ => sqF_nn _)
    (fun _ => sqF_nn _)

/-- Integrate the change of the mean in the energy estimate. -/
lemma move_energy (Q : Grid) :
    √(Q.normInt (fun u => energy S (Ramp.total S h u))) ≤
      √(Q.normInt (atEnergy S h)) + √(Q.normInt (betweenPt S h)) :=
  Q.lift (shift_total S h) (at_nn S h) (between_nn S h)

end

/-! costscaleprice.tex, joint cost with exact splitting of the
conditional and between-point variances (sec:scaleprice). -/

/-- For Hermitian inputs the squared Frobenius norm is the trace of the square. -/
lemma sq_trace (k : 0 ≤ X) : sqF X = tr (X^2) := by
  rw [sqF,dot,k.posSemidef.isHermitian.eq,pow_two]

/-- Split total spread into within-point and between-point variance. -/
lemma split_spread (u : ℝ) : Ramp.spread S h u = withinPt S h u + betweenPt S h u := by
  have k (x : Point F) (l : Line F) : 0 ≤ test h (S.P x l) u := cut_nn _ _
  rw [Ramp.spread,withinPt,betweenPt,varM]
  simp only [cond,varM,Draw.sub,sq_trace (k _ _),pre]
  rw [← sq_trace (total_pos S h u)]
  unfold Ramp.total atPoint bary
  abel

/-- Spectral incidence estimate still needed for the joint bound. -/
def Motion : Prop :=
  ∀ {H : Op ι} (h : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S h) →
    √(Q.normInt (betweenPt S h)) ≤ wedge (√(D₀ S H)) (√(energy S H))

/-- Obtain the joint price from the bound on movement between points. -/
theorem from_motion (m : Motion S) : Joint S := by
  intro H h Q k
  have b := m h Q k
  have a := (move_energy S h Q).trans (add_le_add (sqrt_le_sqrt (point_energy S h k)) b)
  have r := joint_scalar (A_pos S H) (wedge_nn (sqrt_nonneg _) (sqrt_nonneg _)) (A_cap S h)
    a (sqrt_le_iff.mp b).2 (within_end S h k)
  have j := mul_le_mul_of_nonneg_left r span_pos.le
  unfold expense
  change _ ≤ span * (Bill.combined * (√(D₀ S H))^2 + _ + _)
  rw [sq_sqrt (D_pos S h)]
  refine le_trans (le_of_eq ?_) j
  rw [← Grid.norm_add,← show Ramp.spread S h =
    (fun u => withinPt S h u + betweenPt S h u) from funext (split_spread S h)]
  rw [show span = Fee.β^2*Ramp.scale by unfold span Ramp.scale; ring]
  rw [← Q.rescale (Ramp.spread S h),← Q.rescale (fun u => energy S (Ramp.total S h u))]
  ring

end Block
end Grove

end MIPStar.GapFormal.ScalePrice
