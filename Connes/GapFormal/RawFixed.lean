import Connes.GapFormal.RawSlots

/-! costenergy.tex eq:varD. Block recovery at the first-game collision probability. -/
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


namespace Rare
open Block Prompt
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

variable (c : HS.Collision p f err)
include c

omit [Fintype A] [Fintype B] in
/-- Charge changing raw report blocks at the raw collision rate (eq:varD). -/
lemma changing (i j : A) :
    retainRate p f i j - (retainRate p f i j)^2 ≤ err*(1-retainRate p f i j) := by
  by_cases a : i = j
  · simp [a,retainRate,Draw.const]
  have m : retainRate p f i j ≤ err := c i j a
  linarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (probability p f i j).2)]

/-- Apply the rate to each pair of physical report blocks (eq:varD). -/
lemma each (i j : A) :
    p.E (fun w => sqF (P.E i*Prompt.fixed P f H w*P.E j)) -
      sqF (P.E i * mix p.w (Prompt.fixed P f H) * P.E j) ≤
    err * (sqF (P.E i*H*P.E j) -
      p.E (fun w => sqF (P.E i*Prompt.fixed P f H w*P.E j))) := by
  rw [Prompt.single,Prompt.mean,Block.sq_scale]
  linarith only [mul_le_mul_of_nonneg_right (changing p f c i j) (sqF_nn (P.E i*H*P.E j))]

/-- Bound coarse pinching variance at a fixed raw prompt (eq:varD). -/
theorem fixed_bound :
    varM p (Prompt.fixed P f H) ≤ err * p.E (fun w => sqF (off (HS.coarse P (f w)) H)) := by
  simp only [off_sq,Draw.sub,Draw.const]
  change varM p (Prompt.fixed P f H) ≤ err * (sqF H-p.E fun w => sqF (Prompt.fixed P f H w))
  rw [varM]
  simp_rw [resolve_pvm P (Prompt.fixed P f H _),resolve_pvm P (mix _ _),resolve_pvm P H,
    Draw.sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => each P p f H c i j

#print axioms fixed_bound

end Rare

namespace Cut
open Block Ramp
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

variable (a : 0 ≤ H) (Q : Grid)

/-- Transfer the raw bound to the normalized ramp integral (eq:varD). -/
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

#print axioms cut_bound

end Cut

namespace Sample
open Block Ramp Harmonic
variable {H : Op ι} (Q : Scheme) (h : 0 ≤ H)

/-- Transfer the raw bound to the harmonic integral (eq:varD). -/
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

#print axioms line_bound'
end Sample
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
