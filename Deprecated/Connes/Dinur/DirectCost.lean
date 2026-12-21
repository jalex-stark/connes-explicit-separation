import Connes.Dinur.DirectCost

/-! Declarations formerly in `Connes.Dinur.DirectCost` that no main theorem uses. -/

/-! Direct scalar trial combining variation and measured terms before linearization. -/
namespace MIPStar.Connes.Dinur.Transfer
open Real CountLaw
noncomputable section

def AtDirect (N : ℕ) (law : ℕ → ℝ) (r : Rates) (a : Price) (c : Cut) : Prop :=
  Nonempty (DirectTrial r a (pass N law c.j) (pass N law (c.j+1)) ((N:ℝ)-c.j))

theorem AtDirect.toRow {N : ℕ} {law : ℕ → ℝ} {r : Rates} {a : Price} {c : Cut}
    (s : AtDirect N law r a c) : AtRow N law r a c := by
  obtain ⟨t⟩ := s
  refine ⟨⟨t.d, 0, t.y, 0, t.dn, le_rfl, t.yn, ?_, ?_, ?_, ?_⟩⟩
  · simpa using (sqrt_le_sqrt t.cost)
  · simp
  · simpa using t.covariance
  · simpa using t.entropy

#print axioms AtDirect.toRow
end
end MIPStar.Connes.Dinur.Transfer
