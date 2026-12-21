import Connes.GapFormal.BlockJoint

/-! costscaleprice.tex and costenergy.tex eq:varD. Absorb the incidence
term and check both rounded coefficients. -/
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
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Prompt
open Block Bill

/-- Bound the square root of a sum by the sum of square roots. -/
lemma root_sum {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) :
    √(x+y) ≤ √x+√y := by
  rw [sqrt_le_iff,add_sq,sq_sqrt p,sq_sqrt q]
  exact ⟨by positivity,by linarith only [mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

/-- Absorb the incidence term and verify the rounded linear coefficients. -/
lemma absorb {X E D : ℝ} (p : 0 ≤ X) (r : 0 ≤ D)
    (l : √X ≤ √(Grove.h*E) + √(W.s₀*(X+Block.blend*D))) :
    √X ≤ wedge (√D) (√E) := by
  have a : 0 ≤ W.s₀ := by norm_num [W.s₀]
  have b : 0 ≤ Block.blend := by norm_num [Block.blend]
  have v : √W.s₀ ≤ 8053/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  have w : √Grove.h ≤ 7308/1000000 := by rw [sqrt_le_iff]; norm_num [Grove.h]
  have z : √Block.blend ≤ 719363/1000000 := by rw [sqrt_le_iff]; norm_num [Block.blend]
  rw [sqrt_mul h_pos.le,sqrt_mul a] at l
  have m := root_sum p (mul_nonneg b r)
  rw [sqrt_mul b] at m
  have f := mul_le_mul_of_nonneg_right v (sqrt_nonneg (X+Block.blend*D))
  have g := mul_le_mul_of_nonneg_right w (sqrt_nonneg E)
  have k := mul_le_mul_of_nonneg_right z (sqrt_nonneg D)
  unfold wedge varScale energyScale
  linarith only [l,m,f,g,k,sqrt_nonneg E,sqrt_nonneg D]

end Prompt
end

/-! costenergy.tex eq:varD. Resolve a fixed prompt into its full
report blocks. The event that two reports coincide retains a block. -/
section
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Prompt
open Block

variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

section

/-- Coarse pinching keeps the block on agreement of the readings and sets it to zero otherwise. -/
lemma retain (g : A → B) (i j : A) :
    P.E i * pinch (HS.coarse P g) H * P.E j =
      if g i = g j then P.E i * H * P.E j else 0 := by
  rw [Matrix.mul_assoc]
  have k := pinch_right (HS.coarse P g) H (g j)
  have r : (HS.coarse P g).E (g j)*P.E j = P.E j := by rw [coarse_fine,if_pos rfl]
  have l : pinch (HS.coarse P g) H * P.E j = (HS.coarse P g).E (g j) * H * P.E j := by
    simpa only [Matrix.mul_assoc,r] using congrArg (fun X => X*P.E j) k
  rw [l,← Matrix.mul_assoc,← Matrix.mul_assoc,fine_coarse]
  split <;> simp

/-- Probability of retaining a given report block. -/
def retainRate (i j : A) : ℝ := p.E fun w => if f w i = f w j then 1 else 0

/-- Input matrix pinched after a specified coarse reading. -/
def fixed (w : W) := pinch (HS.coarse P (f w)) H

omit [Fintype A] [Fintype B] in
/-- Each retention probability lies between zero and one. -/
lemma probability (i j : A) : 0 ≤ retainRate p f i j ∧ retainRate p f i j ≤ 1 := by
  constructor
  · exact p.nn fun w => by split <;> norm_num
  · exact (p.mono (g:=fun _ => 1) fun w => by split <;> norm_num).trans_eq (p.const _)

/-- The mean pinching scales each report block by its retention probability. -/
lemma mean (i j : A) :
    P.E i * mix p.w (fixed P f H) * P.E j =
      retainRate p f i j • (P.E i*H*P.E j) := by
  simp_rw [← m_left,← m_right,fixed,retain,retainRate,← m_point]
  apply m_cong
  intro w
  split <;> simp

/-- Compute the mean squared norm of one retained block. -/
lemma single (i j : A) : p.E (fun w => sqF (P.E i*fixed P f H w*P.E j)) =
    retainRate p f i j * sqF (P.E i*H*P.E j) := by
  rw [retainRate,← p.scale']
  apply p.cong
  intro w
  rw [fixed,retain]
  split <;> simp [sqF,dot,tr]

end

/-! At a fixed prompt, a changing block
survives on at most the collision fraction. -/
section

/-- Resolve a matrix into all pairs of outcome blocks. -/
lemma resolve_pvm (X : Op ι) :
    sqF X = ∑ i, ∑ j, sqF (P.E i*X*P.E j) := by
  simp only [resolve_r,resolve_l]

variable (c : HS.Collision p f Grove.h)
include c

omit [Fintype A] [Fintype B] in
/-- Bound the variance of a changing block by the collision fraction times its loss. -/
lemma changing (i j : A) :
    retainRate p f i j - (retainRate p f i j)^2 ≤ Grove.h*(1-retainRate p f i j) := by
  by_cases a : i = j
  · simp [a,retainRate,Draw.const]
  have m : retainRate p f i j ≤ Grove.h := c i j a
  linarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (probability p f i j).2)]

/-- Apply the retention bound to one report block. -/
lemma each (i j : A) :
    p.E (fun w => sqF (P.E i*fixed P f H w*P.E j)) -
      sqF (P.E i * mix p.w (fixed P f H) * P.E j) ≤
    Grove.h * (sqF (P.E i*H*P.E j) -
      p.E (fun w => sqF (P.E i*fixed P f H w*P.E j))) := by
  rw [single,mean,Block.sq_scale]
  linarith only [mul_le_mul_of_nonneg_right (changing p f c i j) (sqF_nn (P.E i*H*P.E j))]

/-- Control the variance of coarse pinching by the mean off-diagonal energy. -/
theorem fixed_bound :
    varM p (fixed P f H) ≤ Grove.h * p.E (fun w => sqF (off (HS.coarse P (f w)) H)) := by
  simp only [off_sq,Draw.sub,Draw.const]
  change varM p (fixed P f H) ≤ Grove.h * (sqF H-p.E fun w => sqF (fixed P f H w))
  rw [varM]
  simp_rw [resolve_pvm P (fixed P f H _),resolve_pvm P (mix _ _),resolve_pvm P H,
    Draw.sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => each P p f H c i j

end

/-! costenergy.tex eq:varD in the normalized cutoff norm. -/
open Ramp

variable (a : 0 ≤ H) (Q : Grid)

/-- Transfer the prompt variance bound to the integrated cutoff using contraction (eq:varD). -/
lemma cut_bound (c : HS.Collision p f Grove.h)
    (k : ∀ i j, Paired (pinch_pos (HS.coarse P (f i)) a)
      (pinch_pos (HS.coarse P (f j)) a) Q) :
    Q.normInt (fun u => varM p (fun i => test a (HS.coarse P (f i)) u)) ≤
      Grove.h * p.E (fun i => sqF (off (HS.coarse P (f i)) H)) := by
  refine le_trans ?_ (fixed_bound P p f H c)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [← Grid.norm_mul,← two_draws p (fixed P f H)]
  simp_rw [← two_draws p (fun i => test a (HS.coarse P (f i)) _),Grid.norm_draw]
  exact p.mono fun i => p.mono fun j => lipschitz _ _ (k i j)

end Prompt
end

/-! On incident point and line pairs the
two iterated matrix averages have the same total. -/
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve

variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Prompt
open Block

section
variable (T : Point F → Line F → Op ι)

section

/-- Restrict a point and line array to the parameters of a fixed line. -/
def onLine (w : Line F) (t : F) := T (point c w t) w

/-- Average over incident lines at each point. -/
def pointMean (x : Point F) := mix (through c x).w (T x)
/-- Average over parameters on each line. -/
def lineMean (w : Line F) := mix (Par).w (onLine c T w)
/-- Mean conditional variance along the lines. -/
def lineLoss := (Lns).E fun w => varM (Par) (onLine c T w)
/-- Mean conditional variance at the points. -/
def pointLoss := (Pts).E fun x => varM (through c x) (T x)
/-- Variance of the point means. -/
def change := varM (Pts) (pointMean c T)

/-- The conditional variance along lines is nonnegative. -/
lemma lines_nn : 0 ≤ lineLoss c T := Draw.nn _ fun _ => mpos _ _
/-- The conditional variance at points is nonnegative. -/
lemma points_nn : 0 ≤ pointLoss c T := Draw.nn _ fun _ => mpos _ _
/-- The variance of point means is nonnegative. -/
lemma change_nn : 0 ≤ change c T := mpos _ _

omit [Fintype ι] in
/-- The two orders of incidence averaging give the same matrix. -/
lemma mean_eq :
    mix (Pts).w (pointMean c T) = mix (Lns).w (lineMean c T) := by
  ext i j; apply Complex.ext
  · simp only [pointMean,lineMean,onLine,point,m_re]
    exact through_E c (fun x w => (T x w i j).re)
  · simp only [pointMean,lineMean,onLine,point,m_im]
    exact through_E c (fun x w => (T x w i j).im)

/-- The two conditional variance decompositions give the same total. -/
lemma sums :
    change c T + pointLoss c T = varM (Lns) (lineMean c T) + lineLoss c T := by
  simp only [change,pointLoss,lineLoss,varM,mean_eq,Draw.sub]
  rw [through_E c (fun x w => sqF (T x w))]
  unfold pointMean lineMean onLine point
  abel

/-- Average the line means back over a point's incident lines. -/
def smooth (x : Point F) := mix (through c x).w (lineMean c T)

/-- Bound the discrepancy from the smoothed mean by the variance along lines. -/
lemma discrepancy :
    (Pts).E (fun x => sqF (pointMean c T x-smooth c T x)) ≤ lineLoss c T := by
  have e (x : Point F) := mpos (through c x) (fun w => T x w-lineMean c T w)
  have g := (Pts).mono fun x => sub_nonneg.mp (e x)
  simp only [m_sub] at g
  refine g.trans_eq ?_
  rw [through_E c (fun x w => sqF (T x w-lineMean c T w))]
  unfold lineLoss
  exact (Lns).cong fun w => Block.centered (Par) (onLine c T w)

end

/-! Transfer the sharp centered incidence
bound to the point mean of the matrix-valued readings. -/
variable [CharP F 2] (q : Fintype.card F = 2^18)

include q

/-- Apply centered incidence to the smoothed point array. -/
lemma smooth_bound :
    varM (Pts) (smooth c T) ≤ W.s₀ * varM (Lns) (lineMean c T) := by
  simp only [var_flat,smooth,flat_mix,var_coords,(mean_coords ..).1,(mean_coords ..).2,
    Finset.mul_sum,mul_add]
  exact sum_le_sum fun i _ => add_le_add
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).re))
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).im))

/-- Bound the variation of point means by the two conditional variances and incidence. -/
lemma motion :
    √(change c T) ≤ √(lineLoss c T) + √(W.s₀ * (change c T + pointLoss c T)) := by
  have r := move_var (Pts) (fun x => HS.flat (pointMean c T x))
    (fun x => HS.flat (smooth c T x))
  have d (x : Point F) : N₂ (HS.flat (pointMean c T x)-HS.flat (smooth c T x)) =
      sqF (pointMean c T x-smooth c T x) := flat_sq (pointMean c T x-smooth c T x)
  simp_rw [d,← var_flat] at r
  refine r.trans (add_le_add (sqrt_le_sqrt (discrepancy c T)) (sqrt_le_sqrt ?_))
  rw [sums]
  exact (smooth_bound c T q).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (lines_nn c T)) (by norm_num [W.s₀]))

end

/-! Average change along all scales after
taking the square root of the between-point variance. -/
open Ramp

section
variable [DecidableEq ι] (S : Scan F ι) {H : Op ι} (a : 0 ≤ H) (Q : Grid)

/-- Array of pinched cutoffs on incident point and line pairs. -/
def readings (u : ℝ) (x : Point F) (w : Line F) := test a (S.P x w) u

variable (l : S.lines = through c)
include l

/-- The variation of the point means is the between-point variance. -/
lemma change_eq (u : ℝ) : change c (readings S a u) = betweenPt S a u := by
  simp only [betweenPt,Ramp.atPoint,bary,l]
  rfl

/-- The conditional point loss is the within-point variance. -/
lemma points_eq (u : ℝ) : pointLoss c (readings S a u) = withinPt S a u := by
  simp only [withinPt,l]
  rfl

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Integrate the incidence comparison over the common scale rule. -/
lemma overall :
    √(Q.normInt (betweenPt S a)) ≤
      √(Q.normInt (fun u => lineLoss c (readings S a u))) +
      √(W.s₀ * (Q.normInt (betweenPt S a) + Q.normInt (withinPt S a))) := by
  have g := Q.lift (fun u => motion c (readings S a u) q)
    (fun _ => lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (change_nn _ _) (points_nn _ _)))
  simpa only [change_eq c S a l,points_eq c S a l,Grid.norm_mul,Grid.norm_add] using g

variable (paid : ∀ {H : Op ι} (a : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S a) →
  Q.normInt (fun u => lineLoss c (readings S a u)) ≤ Grove.h * energy S H)
include paid

/-- Deduce the point movement estimate from control of variation along lines. -/
theorem from_line : Motion S := by
  intro H a Q k
  apply absorb (Q.norm_nn (Block.between_nn S a)) (Block.D_pos S a)
  exact (overall c S a Q l q).trans
    (add_le_add (sqrt_le_sqrt (paid a Q k)) (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (within_cap S a k))
        (by norm_num [W.s₀]))))

end

/-! costenergy.tex eq:varD and costscaleprice.tex. Apply the fixed
prompt calculation to the actual coarsened line projectors. -/
variable [DecidableEq F] [DecidableEq ι] (e : Geometry F) (M : Instruments F ι)
local notation "S₁" => (scan e M)

/-- Require each pair of report readings to coincide rarely or identically on a line. -/
def Rare := ∀ w : Line F, HS.Collision (Par)
  (fun t => e.scalar (point c w t)) Grove.h

variable (l : e.lines = through c) (r : Rare c e)
include l r

/-- Control the integrated line variance by the collision rate times energy. -/
lemma line_energy {H : Op ι} (a : 0 ≤ H) (Q : Grid) (k : Fits Q (Ramp.spectra S₁ a)) :
    Q.normInt (fun u => lineLoss c (readings S₁ a u)) ≤ Grove.h * energy S₁ H := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale]
  unfold lineLoss
  rw [Grid.norm_draw]
  apply (Lns).mono
  intro w
  let f t := e.scalar (point c w t)
  exact cut_bound (M.line w) (Par) f H a Q (r w) fun i j =>
    paired_scan S₁ a k (point c w i) w (point c w j) w

variable [CharP F 2]

/-- Obtain the joint estimate for line readouts with the collision dichotomy. -/
theorem joint (q : Fintype.card F = 2^18) : Joint S₁ :=
  from_motion _ (from_line c S₁ l q (fun a Q k => line_energy c e M l r a Q k))

end Prompt

end Grove
end MIPStar.GapFormal.ScalePrice
