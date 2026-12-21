import Connes.Phase3Gap.Spin
import Deprecated.Connes.Phase3Gap.Sectors
import Deprecated.Connes.FocusWitness
import Deprecated.Connes.Sail.Lift

/-! Declarations formerly in `Connes.Phase3Gap.Spin` that no main theorem uses. -/

/-! One price per input and per sign after passage to a common
sector of the approximate central involution. -/
namespace MIPStar.Connes.Phase3Gap.Spin
open Square Crest BlockBias BlockBias.Saber
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 32768
variable {G : Type} [Group G] {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

theorem doubled (m : ∀ i, Moves Z η (RushSaber.fee i) (X i) (Y i)) (h : 0 ≤ η)
    (p : RushSaber.Inputs (Bound Z η) X (-1)) (b : 499/1000 ≤ size Z) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ i, Moves (echo S) η (fee i) (lampFree X i) (lampFree Y i)) ∧
      Inputs (Bound (echo S) η) (lampFree X) (-1) := by
  obtain ⟨S,t,_,hi,hj⟩ := whole m h p b
  exact ⟨S,t,hi,hj⟩

end
end MIPStar.Connes.Phase3Gap.Spin
