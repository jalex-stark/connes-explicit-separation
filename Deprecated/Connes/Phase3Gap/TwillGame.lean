import Connes.Phase3Gap.TwillGame
import Deprecated.Connes.Phase3Gap.BayRecover
import Deprecated.Connes.Phase3Gap.BaySlim

/-! Declarations formerly in `Connes.Phase3Gap.TwillGame` that no main theorem uses. -/

/-! A single square on ten questions per player. Swapping slots two
and twenty-six distributes the conditional rows over all questions. -/
namespace MIPStar.Connes.Phase3Gap.Twill
open Square Crown Tradeoff Slim
open Tradeoff.Single (Reply Plan)
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem glide {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 9*C ≤ 8*2^z) :
    Point.Forces TwillBoard.board z :=
  Glide.forces TwillBoard.valid TwillBoard.ready h e

theorem point_at {i z : ℕ} (f : Point.Forces TwillBoard.board z) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 10 10 15 15 (2*i+2*z+53) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer TwillBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+53 = point_loss i (z+7) 7 by unfold point_loss point_price; omega]
  exact Slim.weak_close equiv v.base.nontrivial v.base.central
    (Bay.good _ _ (Branch.good _ _ hg)) (by decide) layout safeA safeB (Bay.forces ok f) h

#print axioms glide
#print axioms point_at
end MIPStar.Connes.Phase3Gap.Twill
