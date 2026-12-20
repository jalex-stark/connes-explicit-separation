import Connes.GapFormal.Stage
import Connes.GapFormal.TicketStage

/-! Dinur/paper/schedules.tex, first binary amplification. Both values
of the same uniformly sampled affine game, with the mirrors needed later. -/
noncomputable section
namespace MIPStar.GapFormal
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

/-- Finite table certificate for the first row, without assumptions (sec:schedules). -/
theorem questions588 :
    ∃ C : CGame, C.nX = 2^588 ∧ C.nY = 2^588 ∧
      (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 4342/1000000 :=
  initial_stage.bound

#print axioms initial_stage
#print axioms questions588
end MIPStar.GapFormal
