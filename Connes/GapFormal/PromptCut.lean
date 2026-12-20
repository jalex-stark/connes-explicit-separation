import Connes.GapFormal.PromptLoss

/-! costenergy.tex eq:varD in the normalized cutoff norm. -/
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

#print axioms cut_bound
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice
