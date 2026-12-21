import Connes.RootSOS.Costs

/-! Declarations formerly in `Connes.RootSOS.Costs` that no main theorem uses. -/

/-! KAZHDAN.md §2. Errors of signed commutators for a bi-invariant pseudometric.
We require neither separation nor the triangle inequality for any operator norm. -/

namespace MIPStar.Connes.RootSOS

variable {G : Type*} [Group G]

namespace Cost

variable (D : Cost G) {ε : ℝ}

theorem conj (a b c : G) : D.dist (a * b * a⁻¹) (a * c * a⁻¹) = D.dist b c := by
  rw [D.right, D.left]

end Cost
end MIPStar.Connes.RootSOS
