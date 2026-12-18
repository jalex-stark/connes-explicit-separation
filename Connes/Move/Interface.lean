module

public import Connes.CrownReady
public import Connes.GyzInterface

@[expose] public section
/-! The input and padded dimensions for FINITE2.md §7. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
noncomputable section

/-- Common spare dimension for all tuples at the same original dimension. -/
def extra (d : ℕ) : ℕ := d / 2^120

/-- Use a single enlarged ambient algebra for both regularity conclusions. -/
def size (d : ℕ) := d + extra d

instance size_neZero (d : ℕ) [NeZero d] : NeZero (size d) :=
  ⟨(Nat.add_pos_left (NeZero.pos d) _).ne'⟩

/-- Recovered unital algebra with the two tests of FINITE2.md (20).
The trace denominator remains d, even on the stacked space of dimension m. -/
structure Recovered {h m : ℕ} (d : ℕ) (W : Fin (h+h) → UnitaryMatrix m)
    (D : StarSubalgebra ℂ (CMatrix m)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
    rectHSNorm d (X - Z) ≤ 1024 * Real.sqrt (matrixIntertwiningEnergy d W W X) + (1/2)^116
  energy : ∀ X ∈ D, matrixOpNorm X ≤ 1 →
    Real.sqrt (matrixIntertwiningEnergy d W W X) ≤ (1/2)^116

end
end MIPStar.Connes.Move
