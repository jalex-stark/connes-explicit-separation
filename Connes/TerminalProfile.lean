module

public import Connes.Relax.Prepare
public import Connes.Relax.Domain
public import Connes.Ease.Support
public import Connes.CrownFinish
public import Connes.Relax.Shift
public import Connes.Twins.Product

@[expose] public section
/-! TERMINAL §1. Variable constants for transport and the final return.
All displacement costs except lost trace are measured in root units. -/
namespace MIPStar.Connes.Terminal

open ThomGame.Analysis
noncomputable section

structure Profile where
  factor : ℝ
  error : ℝ
  cut : ℝ
  lost : ℝ
  move : ℝ
  omitCost : ℝ
  distance : ℝ
  energy : ℝ

namespace Profile
variable (p : Profile)

/-- Squared distance and trace cost of rounding the range projection. -/
def rounding := 2 * (p.factor * (2*p.cut) + p.error)^2

/-- The coefficient with maximum displacement instead of root energy. -/
def price := p.factor/2

def forward := (p.price*81 + 24)*p.energy + p.distance
def nested := p.price*(6*p.energy) + p.distance
def test := p.price * (4*(p.forward + 2*p.nested) + 24*p.energy) + p.distance
def reverse := 24*(p.forward + 2*p.nested) + 4*p.test + 4*p.nested + 24*p.energy

/-- The transport and normalization checks contain no dimension parameters. -/
structure Valid : Prop where
  factor : 0 < p.factor
  cut : 0 ≤ p.cut
  error : 0 ≤ p.error
  move : 0 ≤ p.move
  omitCost : 0 ≤ p.omitCost
  energy : 0 < p.energy
  distance : 0 < p.distance
  spare : p.rounding ≤ (1/2)^43
  joint : 2*p.cut^2 + 2*p.rounding ≤ p.move^2
  compression : 2*((1/2)^43 + p.lost + p.rounding) ≤ p.omitCost^2
  near : p.omitCost + p.factor * (2*p.move) + p.error ≤ p.distance
  inclusion : 2*(p.error + 2*p.move) ≤ p.energy
  propagate : 128*Crown.tiny 42 ≤ p.energy
  bound : 5*p.energy + 2*(p.price*(3*Crown.tiny 15)+p.distance + p.reverse) ≤ 49/100

end Profile

variable {h m : ℕ} (p : Profile)

structure Recovered (d : ℕ) (W : Fin (h+h) → UnitaryMatrix m)
    (D : StarSubalgebra ℂ (CMatrix m)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
    rectHSNorm d (X - Z) ≤ p.factor * Real.sqrt (matrixIntertwiningEnergy d W W X) + p.error
  energy : ∀ X ∈ D, matrixOpNorm X ≤ 1 →
    Real.sqrt (matrixIntertwiningEnergy d W W X) ≤ p.error

structure Regular {d : ℕ} (U : Fin h → UnitaryMatrix d)
    (A : StarSubalgebra ℂ (CMatrix d)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X-Y) ≤ p.factor * Real.sqrt (Crown.cost U X) + p.distance
  energy : ∀ X ∈ A, matrixOpNorm X ≤ 1 → Real.sqrt (Crown.cost U X) ≤ p.energy

def thermal : Profile :=
  ⟨256,(1/2)^33,(1/2)^52,21*(1/2)^40,3*(1/2)^33,(1/2)^17,(1/2)^16,(1/2)^29⟩

theorem thermal_valid : thermal.Valid := by
  constructor <;> norm_num [thermal,Profile.rounding,Profile.price,Profile.forward,
    Profile.nested,Profile.test,Profile.reverse,Crown.tiny]

#print axioms thermal_valid
end
end MIPStar.Connes.Terminal
