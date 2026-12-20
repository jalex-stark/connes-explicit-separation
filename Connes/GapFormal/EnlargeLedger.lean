import Connes.GapFormal.EnlargeTrial

/-! Dinur/paper/costdirect.tex. Auxiliary spaces leave all the
scalar and vector costs of the trial unchanged. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Enlarge
open BridgePath
variable {ι κ L D X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype L] [Fintype D] [Fintype X]
    (l : Dilation L ι ι) (r : Dilation L κ κ)

variable [Nonempty X] [DecidableEq D] (b : D) {t : Tariff} {f : Fees t}
  {m : Menu X} {V : X → X → D → D → Bool} {q : ℝ} {hq : 0 ≤ q}
  (S : Exposure (m.game V q hq) f.price ι κ)

/-- The dilated midpoint is the image of the original midpoint (sec:direct). -/
lemma middle (p : Draw X) :
    p.center p (bigger l r b S).u (bigger l r b S).v = vec l r (p.center p S.u S.v) := by
  simp only [Draw.center,Draw.mean,bigger,vec,Matrix.mulVec_smul,mulVec_add,mulVec_sum]

/-- Variation about the corresponding center is unchanged by dilation (sec:direct). -/
lemma variation (p : Draw X) (u : ι × κ → ℂ) :
    p.variation p (bigger l r b S).u (bigger l r b S).v (vec l r u) =
      p.variation p S.u S.v u := by
  simp only [Draw.variation,Draw.spread,bigger,diff,len]

/-- The trial ledger is invariant under adding the decoder spaces (sec:direct). -/
lemma loss_book :
    Menu.ledger (bigger l r b S) t = Menu.ledger S t := by
  simp only [Menu.ledger,Menu.tested,same_loss]
  rfl

/-- Enlarging the spaces preserves the total mixed price (sec:direct). -/
lemma costs (p : LocalTests X) :
    p.totalBill (bigger l r b S) = p.totalBill S := by
  simp only [LocalTests.totalBill,LocalTests.billed,same_loss]
  rfl

/-- Enlarging the spaces preserves joint rejection at the lifted center (sec:direct). -/
lemma joint (p : LocalTests X) (u) :
    p.jointCost (bigger l r b S) (vec l r u) = p.jointCost S u := by
  simp only [LocalTests.jointCost,LocalTests.pointCost,same_reject]

/-- Return the detection estimate to the original vector spaces (sec:direct). -/
theorem smaller
    (h : Nonempty (Detection t (Menu.ledger (bigger l r b S) t)
      (N₂ (Menu.center (bigger l r b S))) (Menu.spread (bigger l r b S)))) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  rwa [loss_book,Menu.spread,Menu.center,middle,len,variation] at h

end Enlarge
#print axioms Enlarge.loss_book
#print axioms Enlarge.joint
#print axioms Enlarge.smaller
end MIPStar.GapFormal.ScalePrice
