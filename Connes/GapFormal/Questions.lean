import Connes.GapFormal.TicketStage
import Connes.GapFormal.Advance
import Connes.GapFormal.Charges

/-! Dinur/paper/schedules.tex, first binary amplification. Both values
of the same uniformly sampled affine game, with the mirrors needed later. -/
noncomputable section
namespace MIPStar.GapFormal

section
open Connes.Dinur Connes.Dinur.BridgeJoin
open Affine
open scoped Classical
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 3200000

/-- The first 588-bit stage. Its actual predicate remains an equality comparison and the
commuting witnesses include the opposite measurements (sec:schedules). -/
theorem initial_stage : Stage 588 (4342/1000000) := by
  obtain ⟨p,q,T,cmp,ex,hq⟩ := Start.ticket_stage
  have he : cell T = Ticket.spec.game.toGame.V := by
    funext x y a b
    apply Bool.eq_iff_iff.mpr
    simp only [cell, decide_eq_true_eq, ex, and_true, cmp]
  have hm : Mirrors (cell T) := by rw [he]; exact ticket_mirrors
  exact ⟨Start.Answers (Fin 4),Start.Answers (Fin 4),inferInstance,inferInstance,
    inferInstance,inferInstance,T.win p.code.decode q.code.decode,
    inspection_comparison T ex _ _,inspection_mirrors T hm _ _,hq.le⟩

end

/-! Dinur/paper/subspace.tex, thm:main, direct binary construction.
Start with the independent verified Ticket premise. Each inspected verifier
comes with both value proofs, over the same answer sets and predicate. -/
section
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

/-- Target 2. Existence statement: there is a finite game with a deterministic predicate, two
uniform independent 31-bit questions and a gap exceeding one half (thm:main). The witness is
obtained through classical choice; no table is produced. -/
theorem questions31 :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000 := by
  obtain ⟨W⟩ := schedule_families.2.2.1
  obtain ⟨L⟩ := layouts.2.2
  have h := stage59.terminal (by norm_num) le_rfl W (by decide) L cap31
  rw [show (495/1000 : ℝ) = 0.495 by norm_num]
  exact h

end

end MIPStar.GapFormal
