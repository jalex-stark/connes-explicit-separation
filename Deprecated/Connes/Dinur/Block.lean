import Connes.Dinur.Block
import Deprecated.Connes.Dinur.Doubling

/-! Declarations formerly in `Connes.Dinur.Block` that no main theorem uses. -/

/-! Independent integer and scalar check of the 256-block calculation.
With gap ε>0, n=256*h, Kᵢ=−log pᵢ, put Xᵢ=M Kᵢ/(h ε) and
dᵢ=M sqrt(rᵢ/ε). The two hypotheses in 'StepBounds' are the
log-increment bound and the unsquared matching exposure bound.
No operator-theoretic hypotheses are silently discharged here. -/
namespace MIPStar.Connes.Dinur.Block
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

theorem doubling {ε : ℝ} (h : 0 ≤ ε) :
    min (2*ε) (1/2) ≤ 1-Real.exp (-((7424*35868365/(256*1000000)/(11600/31))*ε)) := by
  apply Doubling.double _ h
  linarith only [Real.log_two_lt_d9]

#print axioms doubling

end
end MIPStar.Connes.Dinur.Block
