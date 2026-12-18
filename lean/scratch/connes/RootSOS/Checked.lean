import scratch.connes.RootSOS.RowChecks
import scratch.connes.RootSOS.FactorChecks

/-! KAZHDAN.md §2. Structural and total cost checks. -/
namespace MIPStar.Connes.RootSOS

set_option maxRecDepth 65536

/-- Exact total weighted number of signed-law steps, before division by 2000000. -/
theorem totalChecked : tally cert.budget 121 = 1211873520 := by decide +kernel

/-- The augmented final site is the empty word. -/
theorem emptyChecked : cert.basis 120 = [] := by decide +kernel

/-- The first six entries are the positive shears. -/
theorem posChecked : ∀ i : Fin 6, cert.basis i.val = [i.val] := by decide +kernel

/-- The next six entries are the inverse shears, in the same order. -/
theorem negChecked : ∀ i : Fin 6, cert.basis (6 + i.val) = [flip i.val] := by
  decide +kernel

#print axioms totalChecked
#print axioms emptyChecked
#print axioms posChecked
#print axioms negChecked

end MIPStar.Connes.RootSOS
