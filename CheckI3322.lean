import Connes.I3322.Main

/-!
The Bell inequality `I₃₃₂₂`: its maximal quantum value is attained, but not in finite dimension.
The statements are repeated in full, then the definitions and the axioms are printed.
-/
set_option pp.fullNames true

open MIPStar

/-- The functional, with outcome `true` as the counted outcome. Marginals are sums over the other
player's outcome, at that player's question `0`. -/
example (p : Corr (Fin 3) (Fin 3) Bool Bool) : I3322.bell p =
    -(p 1 0 true true + p 1 0 true false) - (p 0 0 true true + p 0 0 false true)
      - 2 * (p 0 1 true true + p 0 1 false true)
      + p 0 0 true true + p 0 1 true true + p 1 0 true true + p 1 1 true true
      - p 0 2 true true + p 1 2 true true - p 2 0 true true + p 2 1 true true := by
  simp only [I3322.bell, Fintype.sum_bool]

example : ∃ β : ℝ, 1 / 4 < β ∧ β ≤ 31 / 100 ∧
    IsLUB (I3322.bell '' Tsirelson.q (Fin 3) (Fin 3) Bool Bool) β ∧
    (∀ p ∈ Tsirelson.q (Fin 3) (Fin 3) Bool Bool, I3322.bell p < β) ∧
    IsGreatest (I3322.bell '' Tsirelson.qc (Fin 3) (Fin 3) Bool Bool) β ∧
    ∃ S : I3322.SpatialStrategy (Fin 3) (Fin 3) Bool Bool ℓ²(ℤ, ℂ) ℓ²(ℤ, ℂ),
      I3322.bell S.corr = β :=
  ⟨I3322.β, I3322.main⟩

example : ¬ IsClosed (Tsirelson.q (Fin 3) (Fin 3) Bool Bool) := I3322.not_isClosed_q

#check @MIPStar.I3322.main
#check @MIPStar.I3322.not_isClosed_q
#print MIPStar.I3322.bell
#print MIPStar.I3322.SpatialStrategy
#print MIPStar.I3322.SpatialStrategy.corr
#print MIPStar.Tsirelson.q
#print MIPStar.Tsirelson.qc
#print MIPStar.QStrategy
#print MIPStar.QStrategy.corr
#print MIPStar.CoStrategy
#print MIPStar.CoStrategy.corr

#print axioms MIPStar.I3322.main
#print axioms MIPStar.I3322.not_isClosed_q
