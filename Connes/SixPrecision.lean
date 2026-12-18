import Connes.SixGate
import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Accel.SumPath
import Connes.Accel.Base
import Connes.Weighted.Advance
import Connes.Accel.Sharp
import Connes.Weighted.Weight
import Connes.Weighted.Phase
import Connes.Accel.Six
import Connes.Refine.Reconstruct
import Connes.Ease.Main

/-! RELATIVE §6. Couple the refined overlap estimate to the two different
errors of the transported algebra. Both reconstructions use the same
additional dimension. Only one weak estimate is needed on the lamp. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section

/-- Reconstruction on the smaller padded dimension. -/
def Gives (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Ready U (tiny r) → ∃ A, Ease.Regular (fun i => Ease.pad d (U i)) A

variable {r : ℕ}

theorem Gives.refute (f : Gives r) (up : r ≤ 1919) {d : ℕ} [NeZero d]
    {B : Weighted.Six d} (g : B.Inputs (tiny (r+81)) (tiny 15)) : False := by
  obtain ⟨u,v⟩ := Accel.six_tight (r := r) g.toUnsigned.toStrong (by omega) le_rfl
  obtain ⟨A,a⟩ := f B.H u
  obtain ⟨D,b⟩ := f B.G v
  exact Ease.impossible g (tiny_anti (by omega)) le_rfl a b

end
end MIPStar.Connes.Crown
