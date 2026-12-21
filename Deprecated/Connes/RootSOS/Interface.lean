import Connes.RootSOS.Interface
import Deprecated.Connes.AltMarkov

/-! Declarations formerly in `Connes.RootSOS.Interface` that no main theorem uses. -/

/-! KAZHDAN.md §2, finite-matrix tolerances for the signed laws. -/
namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT

variable {d : ℕ}

/-- The thirty-six laws in `root_check.py`, with tolerance ε in each. -/
def SignedLaws (u : Fin 6 → unitary (M d)) (ε : ℝ) : Prop :=
  AllTriples (Signed (Close ε)) u

end MIPStar.Connes.RootSOS
