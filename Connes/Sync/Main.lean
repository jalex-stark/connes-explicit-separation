module

public import Connes.Sync.Raw
public import Connes.TritKraus
public import Connes.TritFibre
public import Connes.SquarePrecision
public import Connes.TritMass

@[expose] public section
/-! Generic synchronous and rectangular separations with an arbitrary
matrix exclusion threshold and an exact, computable support mass. -/
namespace MIPStar.Connes.Sync

open Square Crown
variable {n m r b w : ℕ} {c : Board n m} {C : ℝ}

/-- Signed group data used for commuting perfection. -/
def Solved (c : Board n m) : Prop :=
  ∃ (G : Type) (_ : Group G) (j : G) (z : Fin m → K → G) (v : Fin n → I → G),
    j ≠ 1 ∧ j*j = 1 ∧ (∀ x : G, j*x = x*j) ∧
      (∀ y t, c.col y = some t → ∀ p, z y p = 1) ∧ c.Fits j z v

end MIPStar.Connes.Sync
