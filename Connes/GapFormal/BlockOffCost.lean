import Connes.GapFormal.BlockMoment

/-! costramp.tex eq:rampdist. Sum the two bounds over all labels. -/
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

namespace Block

section
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}
variable {H : Op ι} (h : 0 ≤ H) (P R : Projectors F ι)

/-- Total projector change cost over all labels. -/
def full (H : Op ι) (P R : Projectors F ι) := ∑ i, delta H (P.E i) (R.E i)
/-- Total discarded cost over all labels. -/
def lost (H : Op ι) (P R : Projectors F ι) := ∑ i, ends H (P.E i) (R.E i)

/-- Summing the row contributions recovers the squared distance. -/
lemma sum_row (s : Xᴴ = X) (Y : Op ι) :
    (∑ i, row X Y (P.E i) (R.E i)) = sqF (X-Y) := by
  rw [diff,dot,s]
  simp only [row,sum_sub_distrib,sum_add_distrib,resolve_r,← Finset.mul_sum,
    ← tr_sum,← Matrix.sum_mul,P.sum,Matrix.mul_one]

include h in
/-- Total discarded cost is at most twice total change. -/
lemma lost_le : lost H P R ≤ 2*full H P R := by
  rw [lost,full,Finset.mul_sum]
  exact sum_le_sum fun i _ =>
    (le_add_of_nonneg_left (sqF_nn _)).trans (match_total h (orth P i) (orth R i))

/-- Integrated squared separation of two tests. -/
def sep (Q : Grid) := Q.normInt (fun u => sqF (test h P u-test h R u))

variable (k : Paired (pinch_pos P h) (pinch_pos R h) Q)
include k

/-- Bound integrated separation by the blended change cost. -/
theorem rampdist : sep h P R Q ≤ 2*blend*full H P R := by
  unfold sep test full
  simp_rw [← sum_row P R (cut_nn (pinch_pos P h) _).posSemidef.isHermitian.eq,
    Grid.norm_sum,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (row_norm _ _ (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
    (pinch_left R H i) (pinch_right R H i) k).trans
    (match_charge _ _ h (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
      (pinch_left R H i) (pinch_right R H i) k)

/-- Bound integrated separation while retaining a deduction for discarded ends. -/
theorem rampends : sep h P R Q ≤ 2*full H P R - (1-1/t)*lost H P R := by
  unfold sep test full lost
  simp_rw [← sum_row P R (cut_nn (pinch_pos P h) _).posSemidef.isHermitian.eq,
    Grid.norm_sum,Finset.mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  exact (row_norm _ _ (orth P i) (orth R i) (pinch_left P H i) (pinch_right P H i)
    (pinch_left R H i) (pinch_right R H i) k).trans
    (match_lip _ _ h (orth P i) (orth R i) (pinch_right P H i) (pinch_left R H i) k)

end

/-! costramp.tex eq:rampdist and costenergy.tex eq:varD. Variance under
a finite law in the Hilbert-Schmidt norm. -/
section
open BridgeLift

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
variable (p : Draw A) (T : A → Op ι)

omit [DecidableEq ι] [Fintype ι] in
/-- Flattening commutes with matrix expectation. -/
lemma flat_mix : flat (mix p.w T) = p.mean (fun i => flat (T i)) := by
  ext i
  simp only [mix,Draw.mean,flat,Matrix.sum_apply,Matrix.smul_apply,
    Finset.sum_apply,Pi.smul_apply]

/-- Variance in squared Frobenius norm. -/
def varM := p.E (fun i => sqF (T i)) - sqF (mix p.w T)

omit [DecidableEq ι] in
/-- Matrix variance equals vector variance after flattening. -/
lemma var_flat : varM p T = var p (fun i => flat (T i)) := by
  simp only [varM,var,flat_sq,← flat_mix]

omit [DecidableEq ι] in
/-- Matrix variance is nonnegative. -/
lemma mpos : 0 ≤ varM p T := (var_flat p T).symm ▸ var_nn _ _

omit [DecidableEq ι] in
/-- Two independent copies have expected squared distance twice the variance. -/
lemma two_draws :
    p.E (fun i => p.E fun j => sqF (T i - T j)) = 2*varM p T := by
  have d (i j : A) : sqF (T i-T j) = N₂ (flat (T i)-flat (T j)) :=
    (flat_sq (T i-T j)).symm
  simp_rw [d,sq_sub,Draw.sub,Draw.add,Draw.scale,Draw.const,
    ← Draw.mean_ip,← Draw.ip_mean,ip_self,var_flat,var]
  ring

omit [DecidableEq ι] in
/-- Mean squared distance from the matrix mean equals variance. -/
lemma centered : p.E (fun i => sqF (T i - mix p.w T)) = varM p T := by
  rw [var_flat]
  have d (i : A) : sqF (T i-mix p.w T) = N₂ (flat (T i)-flat (mix p.w T)) :=
    (flat_sq _).symm
  simp_rw [d,flat_mix]
  change p.spread (fun i => flat (T i)) (p.mean (fun i => flat (T i))) = _
  rw [var_spread,sub_self,show N₂ (0 : ι × ι → ℂ) = 0 by simp [BridgeJoin.sq],add_zero]

/-- Off-diagonal energy of the mean is bounded by the mean energy. -/
lemma off_mean (P : Projectors B ι) :
    sqF (off P (mix p.w T)) ≤ p.E (fun i => sqF (off P (T i))) := by
  rw [off,pinch_mix,← m_sub]
  exact sub_nonneg.mp (mpos p (fun i => off P (T i)))

end

/-! costramp.tex optional joint estimate, control by discarded ends (sec:ramp). -/
open BridgeLift Ramp

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill

variable {Q : Grid}

section
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

include a in
/-- Squared Frobenius norm is monotone on positive operators. -/
lemma norm_mono (k : X ≤ Y) : sqF X ≤ sqF Y := by
  have g := a.trans k
  rw [sqF,sqF,dot,dot,a.posSemidef.isHermitian.eq,g.posSemidef.isHermitian.eq]
  exact (bound_right k a).trans (bound_left k g)

include e in
/-- Bound the squared mass lost under projection by the discarded side. -/
lemma lost_both (k : Xᴴ = X) :
    sqF X - sqF (E*X*E) ≤ 2*sqF (X*(1-E)) := by
  have l := split_l e (X*E)
  rw [← Matrix.mul_assoc] at l
  have m := proj_right e ((1-E)*X)
  rw [Matrix.mul_assoc,← adj ((1-E)*X),conjTranspose_mul,k,
    (orth_complement e).star] at m
  linarith only [m,l,split_r e X]

include e d a in
/-- Charge the loss on one outcome to its discarded block. -/
lemma off_one (c : D*X = X*D) :
    sqF (X*D) - sqF (E*X*E) ≤ 2*sqF (X*D*(1-E)) := by
  have l := part_pos a d c
  have g := HS.pull_le (part_le a d c) E
  rw [e.star] at g
  have r := norm_mono (self_nn l e.star) g
  linarith only [r,lost_both e l.posSemidef.isHermitian.eq]

include a in
/-- Charge total off-diagonal energy to the sum of mismatched blocks. -/
lemma off_bound (P R : Projectors F ι) (c : ∀ i, R.E i*X = X*R.E i) :
    sqF (off P X) ≤ 2 * ∑ i, sqF (X*R.E i*(1-P.E i)) := by
  rw [off_sq,HS.diag_sum,← resolve_r R X,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => off_one a (orth P i) (orth R i) (c i)

end

/-! costramp.tex. Average of the two oriented discarded ends controls
the energy at the point mean (sec:ramp). -/
variable {H : Op ι} (h : 0 ≤ H) (P R : Projectors F ι)

/-- Each outcome projector commutes with the spectral cutoff of its pinching. -/
lemma commute_cut (u : ℝ) (i : F) :
    P.E i * test h P u = test h P u * P.E i :=
  cut_comm (pinch_pos P h) ((pinch_left P H i).trans (pinch_right P H i).symm) u

/-- Oriented sum of discarded block costs. -/
def frontCost (H : Op ι) (P R : Projectors F ι) :=
  ∑ i, sqF (front H (P.E i) (R.E i))

/-- Both orientations of discarded costs give the total lost mass. -/
lemma lost_eq (H : Op ι) :
    lost H P R = frontCost H P R + frontCost H R P := by
  simp only [lost,ends,sum_add_distrib,frontCost]

/-- Bound off-diagonal cutoff energy using the opposite discarded blocks. -/
lemma front_bound (k : Fits Q (eig (pinch_pos R h))) :
    Q.normInt (fun u => sqF (off P (test h R u))) ≤ (2/t) * frontCost H R P := by
  refine (Q.norm_mono fun u => off_bound (cut_nn _ u) P R (commute_cut h R u)).trans_eq ?_
  rw [Grid.norm_mul,Grid.norm_sum,frontCost,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [front_moment _ (pinch_right R H i) k]
  ring

variable (p : Draw A) (T : A → Projectors F ι)

/-- Average discarded costs over two independent prompts. -/
def avglost (H : Op ι) := p.E fun i => p.E fun j => lost H (T i) (T j)

/-- The two orientations contribute equally under independent sampling. -/
lemma symmetric (H : Op ι) :
    avglost p T H = 2 * p.E (fun i => p.E fun j => frontCost H (T j) (T i)) := by
  simp only [avglost,lost_eq,Draw.add,two_mul]
  rw [p.flip p (fun i j => frontCost H (T i) (T j))]

/-- Bound integrated off-diagonal energy of the mean by average discarded cost. -/
lemma off_cost (k : ∀ i, Fits Q (eig (pinch_pos (T i) h))) :
    Q.normInt (fun u => p.E (fun i =>
      sqF (off (T i) (mix p.w fun j => test h (T j) u)))) ≤ avglost p T H/t := by
  have g (u : ℝ) := p.mono fun i =>
    off_mean p (fun j => test h (T j) u) (T i)
  refine (Q.norm_mono g).trans ?_
  simp only [Grid.norm_draw,symmetric]
  refine (p.mono fun i => p.mono fun j => front_bound h (T i) (T j) (k j)).trans_eq ?_
  simp only [Draw.scale]
  ring

end Block
end Grove
end MIPStar.GapFormal.ScalePrice
