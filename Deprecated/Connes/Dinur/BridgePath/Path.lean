import Connes.Dinur.BridgePath.Path

/-! Declarations formerly in `Connes.Dinur.BridgePath.Path` that no main theorem uses. -/

/-! The sampled chord estimate of §6 for both orders of the first two columns. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1000000

variable {L R A B ι κ : Type} [Fintype L] [Fintype R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

variable {S : Board L A B ι κ} {ν : Law L R} {M : L × R → Mask A B} {T : Tests L A B}
  {x : ι × κ → ℂ} {y : L → ι × κ → ℂ} {a e₂ e₃ m₂ m₃ : ℝ}

/-- The common factor in the shift lemma is sqrt(1-P). Substitute
a = A_r, e₂ = E_(t,2), e₃ = E_(t,ℓ), m₂ = D_(r,2)+B₂, m₃ = D_(r,ℓ)+B_ℓ. -/
theorem segment {P : ℝ} (hc : Caps ν M T)
    (h : Costs S x y T (a * Real.sqrt (1-P))
      (e₂ * Real.sqrt (1-P)) (e₃ * Real.sqrt (1-P))
      (m₂ * Real.sqrt (1-P)) (m₃ * Real.sqrt (1-P))) :
    S.sampled ν M x ≤ chordPrice a e₂ e₃ m₂ m₃ * Real.sqrt (1-P) ∧
    S.swap.sampled ν (fun z => (M z).swap) x ≤ chordPrice a e₂ e₃ m₂ m₃ * Real.sqrt (1-P) := by
  rw [← chordPrice_scale]
  exact both_paths hc h

#print axioms segment
end MIPStar.Connes.Dinur.BridgePath
