module

public import Connes.RootSOS.Spec
public import Connes.AltMarkov

@[expose] public section
/-! KAZHDAN.md §2, finite-matrix tolerances for the signed laws. -/
namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT

variable {d : ℕ}

/-- Error at most ε in unsquared normalized Hilbert–Schmidt distance. -/
def Close (ε : ℝ) (a b : unitary (M d)) : Prop := q (a.val - b.val) ≤ ε ^ 2

/-- Eighteen unsigned root laws on the six unitaries. -/
def UnsignedLaws (u : Fin 6 → unitary (M d)) (ε : ℝ) : Prop :=
  AllTriples (Laws (Close ε)) u

/-- The thirty-six laws in `root_check.py`, with tolerance ε in each. -/
def SignedLaws (u : Fin 6 → unitary (M d)) (ε : ℝ) : Prop :=
  AllTriples (Signed (Close ε)) u

end MIPStar.Connes.RootSOS
