import Connes.GapFormal.RawPair

/-! costenergy.tex eq:varD. Centered Cauchy inequality on nonuniform fibres. -/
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

section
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

section
variable (p : Draw A) (X Y : A → ι → ℂ)
/-- Real covariance of two vector arrays. -/
def cov := p.E (fun i => ip (X i) (Y i)) - ip (p.mean X) (p.mean Y)

/-- Mean centered square is the variance. -/
lemma norm_center : p.E (fun i => N₂ (X i-p.mean X)) = var p X := by
  simp only [sq_sub,Draw.sub,Draw.add,Draw.scale,Draw.const,← Draw.ip_mean,ip_self,var]
  ring

/-- Apply Cauchy–Schwarz to the two centered arrays. -/
lemma cov_bound : cov p X Y ≤ √(var p X)*√(var p Y) := by
  have g (u v : ι → ℂ) : ip u v ≤ √(N₂ u)*√(N₂ v) := by
    rw [← sqrt_mul (sq_nonnegative _)]
    exact le_sqrt_of_sq_le (cauchy u v)
  have h := p.cs (fun i => sq_nonnegative (X i - p.mean X))
    (fun i => sq_nonnegative (Y i - p.mean Y))
    (fun i => g (X i-p.mean X) (Y i-p.mean Y))
  rw [norm_center,norm_center] at h
  simp only [ip_sub_r,ip_sub_l,Draw.sub,Draw.const,← Draw.mean_ip,← Draw.ip_mean] at h
  unfold cov
  linarith only [h]

end

variable (X Y : L → T → ι → ℂ)

/-- Split the overall covariance into within-line and between-line terms. -/
lemma split_cov :
    (Lns).E (fun w => cov (Par) (X w) (Y w)) +
    cov (Lns) (fun w => (Par).mean (X w)) (fun w => (Par).mean (Y w)) =
    (Lns).E (fun w => (Par).E fun i => ip (X w i) (Y w i)) -
    ip ((Lns).mean fun w => (Par).mean (X w)) ((Lns).mean fun w => (Par).mean (Y w)) := by
  simp only [cov,Draw.sub]
  ring

/-- Bound average within-line covariance using the two mean variances. -/
lemma cov_avg :
    (Lns).E (fun w => cov (Par) (X w) (Y w)) ≤
      √((Lns).E (fun w => var (Par) (X w)))*√((Lns).E (fun w => var (Par) (Y w))) :=
  (Lns).cs (fun _ => var_nn _ _) (fun _ => var_nn _ _) fun _ => cov_bound _ _ _

/-- Decompose total variance by conditioning on the line. -/
lemma var_split :
    (Lns).E (fun w => var (Par) (X w)) + var (Lns) (fun w => (Par).mean (X w)) =
    (Lns).E (fun w => (Par).E fun i => N₂ (X w i)) -
      N₂ ((Lns).mean fun w => (Par).mean (X w)) := by
  simp only [var,Draw.sub]
  ring

end Slots

end

/-! costenergy.tex. Split point variance into within-line and between-line covariances (sec:energy). -/
section

omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

variable (Y : Point F → Line F → ι → ℂ)

/-- Mean of a point and line array at each point. -/
def localAvg {e : Geometry F} (Y : Point F → Line F → ι → ℂ) (x : Point F) :=
  (e.lines x).mean (Y x)
/-- Restrict the array to a raw line and its sampled parameters. -/
def row (w : L) (i : T) := Y (s.atPt w i) (s.prompt w i)
/-- Read a point function along sampled parameters. -/
def sampled (f : Point F → ι → ℂ) (w : L) (i : T) := f (s.atPt w i)
/-- Average the restricted array on each line. -/
def perLine (w : L) := (Par).mean (s.row Y w)
local notation "U" => (localAvg (e:=e) Y)
local notation "Y₁" => (s.row Y)
local notation "U₁" => (s.sampled (localAvg (e:=e) Y))

omit [Fintype ι] in
/-- Averaging line means gives the overall point mean. -/
lemma global_mean : (Lns).mean (s.perLine Y) = (Pts).mean U := by
  funext i
  apply Complex.ext
  · simp only [perLine,row,localAvg,(mean_coords ..).1]
    exact (s.incidence (fun x w => (Y x w i).re)).symm
  · simp only [perLine,row,localAvg,(mean_coords ..).2]
    exact (s.incidence (fun x w => (Y x w i).im)).symm

/-- Recover variance of the conditional point mean through the two covariance terms. -/
lemma cov_identity :
    (Lns).E (fun w => cov (Par) (U₁ w) (Y₁ w)) +
      cov (Lns) (s.along U) (s.perLine Y) = var (Pts) U := by
  rw [show s.along U = (fun w => (Par).mean (U₁ w)) by rfl]
  unfold perLine
  rw [split_cov]
  change (Lns).E _ - ip ((Lns).mean (s.along U)) ((Lns).mean (s.perLine Y)) = _
  rw [s.along_mean,s.global_mean,var]
  congr 1
  unfold sampled row
  rw [← s.incidence (fun x w => ip (U x) (Y x w))]
  simp only [← Draw.mean_ip,localAvg,ip_self]

/-- Conditioning the sampled point array preserves the total variance decomposition. -/
lemma slot_sum (f : Point F → ι → ℂ) :
    (Lns).E (fun w => var (Par) (s.sampled f w)) + var (Lns) (s.along f) =
      var (Pts) f := by
  have a := var_split (s.sampled f)
  change _ + var (Lns) (s.along f) = _ - N₂ ((Lns).mean (s.along f)) at a
  rw [s.along_mean] at a
  unfold sampled at a
  rwa [s.mass (fun x => N₂ (f x))] at a

/-- Relate the two line variances to the two conditional point variances. -/
lemma row_sum :
    (Lns).E (fun w => var (Par) (Y₁ w)) + var (Lns) (s.perLine Y) =
      var (Pts) U + (Pts).E (fun x => var (e.lines x) (Y x)) := by
  have a := var_split Y₁
  change _ + var (Lns) (s.perLine Y) = _ - N₂ ((Lns).mean (s.perLine Y)) at a
  rw [s.global_mean] at a
  rw [a]
  simp only [var,Draw.sub,← s.incidence (fun x w => N₂ (Y x w)),row,localAvg]
  ring

end Slots

end

/-! Variance estimate without choosing conditional padded lines. -/

omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

variable (Y : Point F → Line F → ι → ℂ)
local notation "U" => (localAvg (e:=e) Y)
local notation "Y₁" => (s.row Y)
local notation "U₁" => (s.sampled (localAvg (e:=e) Y))

/-- Solve the centered covariance inequality for the root variance. -/
lemma combine {X J V W Z Y : ℝ} (p : 0 ≤ X) (q : J ≤ X) (r : V ≤ Y)
    (a : Z ≤ rep*X) (b : X ≤ √J*√W + √Z*√V) :
    √X ≤ √W + √(rep*Y) := by
  rcases p.eq_or_lt with g|g
  · rw [← g,sqrt_zero]
    positivity
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr g)
  rw [mul_self_sqrt p,mul_add]
  refine b.trans (add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_sqrt q) (sqrt_nonneg _)) ?_)
  rw [sqrt_mul (by norm_num [rep] : 0 ≤ rep),← mul_assoc, mul_comm (√X),← sqrt_mul
    (by norm_num [rep] : 0 ≤ rep)]
  exact mul_le_mul (sqrt_le_sqrt a) (sqrt_le_sqrt r) (sqrt_nonneg _) (sqrt_nonneg _)

/-- Bound point variation directly from the incidence law of the padded prompts. -/
lemma variance :
    √(var (Pts) U) ≤ √((Lns).E (fun w => var (Par) (Y₁ w))) +
      √(rep*(var (Pts) U + (Pts).E (fun x => var (e.lines x) (Y x)))) := by
  have a := add_le_add (cov_avg U₁ Y₁) (cov_bound (Lns) (s.along U) (s.perLine Y))
  rw [cov_identity] at a
  refine combine (var_nn _ _) ?_ ?_ (s.along_bound U) a
  · exact (le_add_of_nonneg_right (var_nn _ _)).trans_eq (s.slot_sum U)
  · exact (le_add_of_nonneg_left ((Lns).nn fun _ => var_nn _ _)).trans_eq (s.row_sum Y)

open Block

/-- Mean within-line variance of sampled matrices. -/
def lineVar (Z : Point F → Line F → Op ι) :=
  (Lns).E fun w => varM (Par) (fun i => Z (s.atPt w i) (s.prompt w i))

/-- Apply the covariance estimate to a matrix-valued array. -/
lemma matrix (Z : Point F → Line F → Op ι) :
    √(varM (Pts) (fun x => mix (e.lines x).w (Z x))) ≤ √(s.lineVar Z) +
      √(rep*(varM (Pts) (fun x => mix (e.lines x).w (Z x)) +
        (Pts).E fun x => varM (e.lines x) (Z x))) := by
  simp only [lineVar,var_flat,flat_mix]
  exact s.variance (fun x w => HS.flat (Z x w))

end Slots

end

/-! Block recovery at the first-game collision probability. -/
section

namespace Rare
open Block Prompt
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

variable (c : HS.Collision p f err)
include c

omit [Fintype A] [Fintype B] in
/-- Charge changing raw report blocks at the raw collision rate. -/
lemma changing (i j : A) :
    retainRate p f i j - (retainRate p f i j)^2 ≤ err*(1-retainRate p f i j) := by
  by_cases a : i = j
  · simp [a,retainRate,Draw.const]
  have m : retainRate p f i j ≤ err := c i j a
  linarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (probability p f i j).2)]

/-- Apply the rate to each pair of physical report blocks. -/
lemma each (i j : A) :
    p.E (fun w => sqF (P.E i*Prompt.fixed P f H w*P.E j)) -
      sqF (P.E i * mix p.w (Prompt.fixed P f H) * P.E j) ≤
    err * (sqF (P.E i*H*P.E j) -
      p.E (fun w => sqF (P.E i*Prompt.fixed P f H w*P.E j))) := by
  rw [Prompt.single,Prompt.mean,Block.sq_scale]
  linarith only [mul_le_mul_of_nonneg_right (changing p f c i j) (sqF_nn (P.E i*H*P.E j))]

/-- Bound coarse pinching variance at a fixed raw prompt. -/
theorem fixed_bound :
    varM p (Prompt.fixed P f H) ≤ err * p.E (fun w => sqF (off (HS.coarse P (f w)) H)) := by
  simp only [off_sq,Draw.sub,Draw.const]
  change varM p (Prompt.fixed P f H) ≤ err * (sqF H-p.E fun w => sqF (Prompt.fixed P f H w))
  rw [varM]
  simp_rw [resolve_pvm P (Prompt.fixed P f H _),resolve_pvm P (mix _ _),resolve_pvm P H,
    Draw.sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => each P p f H c i j

end Rare

namespace Cut
open Block Ramp
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

variable (a : 0 ≤ H) (Q : Grid)

/-- Transfer the raw bound to the normalized ramp integral. -/
lemma cut_bound (c : HS.Collision p f err)
    (k : ∀ i j, Paired (pinch_pos (HS.coarse P (f i)) a)
      (pinch_pos (HS.coarse P (f j)) a) Q) :
    Q.normInt (fun u => varM p (fun i => test a (HS.coarse P (f i)) u)) ≤
      err * p.E (fun i => sqF (off (HS.coarse P (f i)) H)) := by
  refine le_trans ?_ (Rare.fixed_bound P p f H c)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← Grid.norm_mul,← two_draws p (Prompt.fixed P f H)]
  simp_rw [← two_draws p (fun i => test a (HS.coarse P (f i)) _),Grid.norm_draw]
  exact p.mono fun i => p.mono fun j => lipschitz _ _ (k i j)

end Cut

namespace Sample
open Block Ramp Harmonic
variable {H : Op ι} (Q : Scheme) (h : 0 ≤ H)

/-- Transfer the raw bound to the harmonic integral. -/
lemma line_bound' [DecidableEq B] (C : Projectors A ι)
    (p : Draw F) (f : F → A → B) (r : HS.Collision p f err)
    (k : ∀ i j, Link (pinch_pos (HS.coarse C (f i)) h)
      (pinch_pos (HS.coarse C (f j)) h) Q) :
    Q.avg (fun u => varM p (fun i => sample Q h (HS.coarse C (f i)) u)) ≤
      2*(err * p.E (fun i => sqF (off (HS.coarse C (f i)) H))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Rare.fixed_bound C p f H r) (by norm_num))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← Grid.mul,← two_draws p (Prompt.fixed C f H),← Draw.scale]
  simp_rw [← two_draws p (fun i => sample Q h (HS.coarse C (f i)) _),Grid.draw]
  refine p.mono fun i => ?_
  rw [← Draw.scale]
  refine p.mono fun j => ?_
  simpa only [Matrix.mul_one,Matrix.one_mul] using Harmonic.lipschitz _ _ Q (k i j) 1

end Sample

end

/-! Supply the ramp motion bound for the first-game scanner (sec:energy). -/
open Real Decoder

variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)
open Block Ramp

namespace Probe

variable [DecidableEq F] {s : Slots e L T} {M : Instruments F ι} (p : Probe s M B)
local notation "S₁" => (scan e M)

variable {H : Op ι} (a : 0 ≤ H)

section

/-- Verify the raw coefficients after absorbing the repeated variance term. -/
lemma absorb {X E D : ℝ} (p : 0 ≤ X) (r : 0 ≤ D)
    (l : √X ≤ √(err*E) + √(rep*(X+Block.blend*D))) :
    √X ≤ margin (√D) (√E) := by
  have a : 0 ≤ rep := by norm_num [rep]
  have b : 0 ≤ Block.blend := by norm_num [Block.blend]
  have v : √rep ≤ 2/1000 := by rw [sqrt_le_iff]; norm_num [rep]
  have w : √err ≤ 43/1000 := by rw [sqrt_le_iff]; norm_num [err]
  have z : √Block.blend ≤ 719363/1000000 := by rw [sqrt_le_iff]; norm_num [Block.blend]
  rw [sqrt_mul (by norm_num [err] : 0 ≤ err),sqrt_mul a] at l
  have m := Prompt.root_sum p (mul_nonneg b r)
  rw [sqrt_mul b] at m
  have f := mul_le_mul_of_nonneg_right v (sqrt_nonneg (X+Block.blend*D))
  have g := mul_le_mul_of_nonneg_right w (sqrt_nonneg E)
  have k := mul_le_mul_of_nonneg_right z (sqrt_nonneg D)
  unfold margin
  linarith only [l,m,f,g,k,sqrt_nonneg E,sqrt_nonneg D]

include p in
/-- Pay for raw line variation by the raw collision rate times energy. -/
lemma energy_line (Q : Grid) (k : Fits Q (Ramp.spectra S₁ a)) :
    Q.normInt (fun u => s.lineVar (Prompt.readings S₁ a u)) ≤ err * energy S₁ H := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  rw [show (S₁).lines = e.lines from rfl,
    s.incidence (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale]
  unfold Slots.lineVar Prompt.readings
  rw [Grid.norm_draw]
  apply (Lns).mono
  intro w
  simp only [p.observed]
  apply Cut.cut_bound (p.Q w) (Par) (p.read w) H a Q (p.collision w)
  intro i j
  rw [← p.observed,← p.observed]
  exact paired_scan S₁ a k _ _ _ _

/-- Integrate the between-point estimate for the ramp. -/
lemma ramp_move (Q : Grid) :
    √(Q.normInt (betweenPt S₁ a)) ≤
      √(Q.normInt (fun u => s.lineVar (Prompt.readings S₁ a u))) +
      √(rep * (Q.normInt (betweenPt S₁ a) + Q.normInt (withinPt S₁ a))) := by
  rw [← Grid.norm_add,← Grid.norm_mul]
  exact Q.lift (fun u => s.matrix (Prompt.readings S₁ a u))
    (fun _ => (Lns).nn fun _ => mpos _ _) (fun _ => mul_nonneg (by norm_num [rep])
      (add_nonneg (Block.between_nn S₁ a _) (Block.within_nn S₁ a _)))

include p in
/-- The raw measurements meet the required ramp movement bound. -/
theorem moves : Moves S₁ := by
  intro H a Q k
  apply absorb (Q.norm_nn (Block.between_nn S₁ a)) (Block.D_pos S₁ a)
  exact (ramp_move (s:=s) a Q).trans
    (add_le_add (sqrt_le_sqrt (p.energy_line a Q k)) (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (within_cap S₁ a k))
        (by norm_num [rep]))))

end

/-! costweighted.tex and costenergy.tex. Supply harmonic motion for the same scanner (sec:weighted). -/
open Harmonic

variable (Q : Scheme)

include p in
/-- Bound raw harmonic line variation including the embedding factor. -/
lemma harmonic_line (k : Book Q a (scan e M)) :
    Q.avg (fun u => s.lineVar (Harmonic.observed Q a S₁ u)) ≤ 2*(err * energy S₁ H) := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  rw [show (S₁).lines = e.lines from rfl,
    s.incidence (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale,← Draw.scale]
  unfold Slots.lineVar Harmonic.observed
  rw [Grid.draw]
  apply (Lns).mono
  intro w
  simp only [p.observed]
  apply Sample.line_bound' Q a (p.Q w) (Par) (p.read w) (p.collision w)
  intro i j
  rw [← p.observed,← p.observed]
  exact k.pair _ _ _ _

/-- Integrate the incidence estimate for the harmonic samples. -/
lemma harmonic_move :
    √(Q.avg (variety Q a S₁)) ≤
      √(Q.avg (fun u => s.lineVar (Harmonic.observed Q a S₁ u))) +
      √(rep * (Q.avg (variety Q a S₁) + Q.avg (intra Q a S₁))) := by
  rw [← Grid.add,← Grid.mul]
  exact lift_avg Q (fun u => s.matrix (Harmonic.observed Q a S₁ u))
    (fun _ => (Lns).nn fun _ => mpos _ _) (fun _ => mul_nonneg (by norm_num [rep])
      (add_nonneg (variety_nn Q a S₁ _) (intra_nn Q a S₁ _)))

include p in
/-- Provide the harmonic movement estimate for the raw measurements. -/
theorem travel : Travel S₁ := by
  intro H a Q k
  exact (harmonic_move (s:=s) a Q).trans
    (add_le_add (sqrt_le_sqrt (p.harmonic_line a Q k)) le_rfl)

end Probe

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
