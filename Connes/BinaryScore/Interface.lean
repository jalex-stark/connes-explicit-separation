import LeanMipstar.Game.Basic

/-! A perfect strategy with one binary copy of each Alice event. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

def bits {m : ℕ} (h : m=2) : Bool ≃ Fin m :=
  finTwoEquiv.symm.trans (finCongr h.symm)

#print axioms bits
end MIPStar.Connes.BinaryScore
