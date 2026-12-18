module

public import Connes.Restack.Final
public import Connes.Refine.Recover

@[expose] public section
/-! From the new overlapping cover to the algebra required by Ease. -/

namespace MIPStar.Connes.Refine
open ThomGame.Analysis Matrix

variable {d h n : ℕ} [NeZero d] [NeZero h]

theorem from_cover {U : Fin h → UnitaryMatrix d} (C : OverlapCover U n)
    {b : ℝ} (g : Crown.Ready U b) (hb : b ≤ (1/2:ℝ)^222) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m) (Y : Matrix (Fin m) (Fin d) ℂ)
      (D : StarSubalgebra ℂ (CMatrix m)), Recovered (h := h) d W D ∧
      IsStarProjection (Yᴴ * Y) ∧ matrixTraceReal d (1 - Yᴴ * Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 := by
  obtain ⟨m,h₀,W,Y,P,hne,hm,hs,hy,hc,hi⟩ := Restack.stack_sharp C g hb
  letI : NeZero m := h₀
  obtain ⟨D,hD⟩ := recover W P hne hm hs
  exact ⟨m,h₀,W,Y,D,hD,hy,hc,hi⟩

end MIPStar.Connes.Refine
