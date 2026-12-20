import Connes.GapFormal.First
import Connes.GapFormal.Advance
import Connes.GapFormal.Charges

/-! Dinur/paper/subspace.tex, thm:main, direct binary construction.
Start with the independent verified Ticket premise. Each inspected verifier
comes with both value proofs, over the same answer sets and predicate. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgePath Affine
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- First closed trial of sec:schedules, from 588 to 66 question bits. -/
theorem stage66 : Stage 66 0.000392 := by
  obtain ⟨W⟩ := schedule_families.1
  obtain ⟨L⟩ := layouts.1
  exact initial_stage.closed (by norm_num) (by norm_num) W (by decide) L cap66

/-- Second closed trial of sec:schedules, from 66 to 59 question bits. -/
theorem stage59 : Stage 59 0.000317 := by
  obtain ⟨W⟩ := schedule_families.2.1
  obtain ⟨L⟩ := layouts.2.1
  exact stage66.closed (by norm_num) (by norm_num) W (by decide) L cap59

/-- Target 2. An actual finite, deterministic game table with two uniform independent 31-bit
questions and a gap exceeding one half (thm:main). -/
theorem questions31 :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000 := by
  obtain ⟨W⟩ := schedule_families.2.2.1
  obtain ⟨L⟩ := layouts.2.2
  have h := stage59.terminal (by norm_num) le_rfl W (by decide) L cap31
  rw [show (495/1000 : ℝ) = 0.495 by norm_num]
  exact h

#print axioms stage66
#print axioms stage59
#print axioms questions31
end MIPStar.GapFormal
