module

public import Connes.Move.Locate
public import Connes.Move.Regular
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §§7–8 with a 2^-39 reconstruction tolerance.
The error in energy has a separate, smaller tolerance. -/
namespace MIPStar.Connes.Relax

open Matrix ThomGame.Analysis
noncomputable section

/-- Spare dimension shared by the two finite algebras. -/
def extra (d : ℕ) := d / 2^43

/-- The actual dimension of the two regular tuples. -/
def size (d : ℕ) := d + extra d

instance size_neZero (d : ℕ) [NeZero d] : NeZero (size d) :=
  ⟨(Nat.add_pos_left (NeZero.pos d) _).ne'⟩

/-- Additive uniform distance tolerance in the padded dimension. -/
def distanceTol : ℝ := (1/2)^19

/-- Uniform energy-root bound for contractions in the moved algebra. -/
def energyTol : ℝ := (1/2)^35

theorem distance_pos : 0 < distanceTol := by norm_num [distanceTol]
theorem energy_pos : 0 < energyTol := by norm_num [energyTol]

/-- FINITE2 (22) with separate tolerances for the distance and energy tests. -/
structure Regular {d h : ℕ} (U : Fin h → UnitaryMatrix d)
    (A : StarSubalgebra ℂ (CMatrix d)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X-Y) ≤ 2048 * Real.sqrt (Crown.cost U X) + distanceTol
  energy : ∀ X ∈ A, matrixOpNorm X ≤ 1 → Real.sqrt (Crown.cost U X) ≤ energyTol

end
end MIPStar.Connes.Relax
