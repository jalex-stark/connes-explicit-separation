import Connes.GapFormal.PromptBlock

/-! costenergy.tex eq:varD. At a fixed prompt, a changing block
survives on at most the collision fraction. -/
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

namespace Prompt
open Block
variable {W : Type} [Fintype W] [DecidableEq B] (P : Projectors A ι)
  (p : Draw W) (f : W → A → B) (H : Op ι)

/-- Resolve a matrix into all pairs of outcome blocks (eq:varD). -/
lemma resolve_pvm (X : Op ι) :
    sqF X = ∑ i, ∑ j, sqF (P.E i*X*P.E j) := by
  simp only [resolve_r,resolve_l]

variable (c : HS.Collision p f Grove.h)
include c

omit [Fintype A] [Fintype B] in
/-- Bound the variance of a changing block by the collision fraction times its loss (eq:varD). -/
lemma changing (i j : A) :
    retainRate p f i j - (retainRate p f i j)^2 ≤ Grove.h*(1-retainRate p f i j) := by
  by_cases a : i = j
  · simp [a,retainRate,Draw.const]
  have m : retainRate p f i j ≤ Grove.h := c i j a
  linarith only [mul_le_mul_of_nonneg_right m (sub_nonneg.mpr (probability p f i j).2)]

/-- Apply the retention bound to one report block (eq:varD). -/
lemma each (i j : A) :
    p.E (fun w => sqF (P.E i*fixed P f H w*P.E j)) -
      sqF (P.E i * mix p.w (fixed P f H) * P.E j) ≤
    Grove.h * (sqF (P.E i*H*P.E j) -
      p.E (fun w => sqF (P.E i*fixed P f H w*P.E j))) := by
  rw [single,mean,Block.sq_scale]
  linarith only [mul_le_mul_of_nonneg_right (changing p f c i j) (sqF_nn (P.E i*H*P.E j))]

/-- Control the variance of coarse pinching by the mean off-diagonal energy (eq:varD). -/
theorem fixed_bound :
    varM p (fixed P f H) ≤ Grove.h * p.E (fun w => sqF (off (HS.coarse P (f w)) H)) := by
  simp only [off_sq,Draw.sub,Draw.const]
  change varM p (fixed P f H) ≤ Grove.h * (sqF H-p.E fun w => sqF (fixed P f H w))
  rw [varM]
  simp_rw [resolve_pvm P (fixed P f H _),resolve_pvm P (mix _ _),resolve_pvm P H,
    Draw.sum,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => each P p f H c i j

#print axioms fixed_bound
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
