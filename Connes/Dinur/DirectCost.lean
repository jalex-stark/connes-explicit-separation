import Connes.Dinur.TrialCost

/-! Direct scalar trial combining variation and measured terms before linearization. -/
namespace MIPStar.Connes.Dinur.Transfer
open Real CountLaw
noncomputable section

/-- y is the mean squared norm in the independent law, including variation.
The direct operator estimate has already been charged against both kinds
of trials in d. All quantities allow subnormalization. -/
structure DirectTrial (r : Rates) (a : Price) (p q m : ℝ) where
  y : ℝ
  d : ℝ
  yn : 0 ≤ y
  dn : 0 ≤ d
  cost : r.gap*y ≤ a.h*(p-q)+a.t*d
  covariance : m*(p-y)^2 ≤ r.var*(p*(1-p))
  entropy : m*d ≤ 2*(-p*log p)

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
