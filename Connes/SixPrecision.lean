module

public import Connes.SixGate
public import Connes.Weighted.Itinerary
public import Connes.Weighted.Propagate
public import Connes.Accel.SumPath
public import Connes.Accel.Base
public import Connes.Weighted.Advance
public import Connes.Accel.Sharp
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase
public import Connes.Accel.Six
public import Connes.Refine.Reconstruct
public import Connes.Ease.Main

@[expose] public section
/-! RELATIVE §6. Couple the refined overlap estimate to the two different
errors of the transported algebra. Both reconstructions use the same
additional dimension. Only one weak estimate is needed on the lamp. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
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
