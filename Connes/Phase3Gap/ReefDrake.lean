import Connes.Phase3Gap.ReefRecover
import Connes.Phase3Gap.DrakeGame

/-! Direct error bound for the twice compressed game. -/
namespace MIPStar.Connes.Phase3Gap.Drake
open Square Crown Tradeoff Bundle Bay
set_option maxHeartbeats 34000000
set_option maxRecDepth 65536

theorem shield {C : ℝ} {z : ℕ} (h : Point.Reading Saber.table C) (e : 111*C ≤ 32*2^z) :
    Point.Forces board z :=
  Gust.forces (n:=50) (m:=29) (t:=11) (l:=39) (code:=rules) (col:=columns) (marks:=marks) DrakeBoard.valid DrakeBoard.ready
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sync verified h e

theorem reduced {i z : ℕ} (f : Point.Forces board z) (h : ¬ Point.Witness (tiny i)) :
    Result small 4 4 40 39 (2*i+2*z+50) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer DrakeBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*i+2*z+50 = Phase3Wing.Twill.Bundle.point_bits i z 0 4 by
    unfold Phase3Wing.Twill.Bundle.point_bits Phase3Wing.Twill.Bundle.point_budget; omega]
  exact Phase3Wing.Twill.Bundle.weak_close equiv safeA safeB v.base.nontrivial v.base.central
    (Skiff.good _ (Bay.good _ _ (Branch.good _ _ hg))) (by decide) routing f h

#print axioms shield
#print axioms reduced
end MIPStar.Connes.Phase3Gap.Drake
