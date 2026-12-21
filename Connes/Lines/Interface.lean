import Connes.Move.Scale
import Connes.Twins.Interface
import Connes.GyzInterface

/-! FINITE2.md §6. Reconstruction on the larger matrix space. -/
namespace MIPStar.Connes.Lines

open AltPort
noncomputable section

/-- Target form of (20), with the original trace denominator d. -/
def Statement : Prop :=
  ∀ {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (W : Fin (h+h) → UnitaryMatrix m) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70)),
    (∀ i, P.E i ≠ 0) → m ≤ 3*d → Twins.NormalSmooth W →
      ∃ D, Move.Recovered (h := h) d W D

/-- The scalar gap of each nonzero corner after pruning. -/
def gap : ℝ := (1/2)^70

end
end MIPStar.Connes.Lines
