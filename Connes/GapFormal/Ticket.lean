import Connes.Dinur.TicketGame
import Connes.GapFormal.Average
import Connes.GapFormal.Tables

/-! The Ticket premise from paper/ticketpremise.tex and the free comparison
power in paper/power.tex, thm:rate. This also checks the integer-table transport. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 320

/-- Uniform nonempty cells are a product law (thm:rate). -/
theorem uniform_correlation {X Y A B : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (G : Game X Y A B) (h : ∀ x y, G.w x y = 1) :
    Correlation G 0 := by
  refine correlation_product G (fun _ => (Fintype.card X : ℝ)⁻¹)
    (fun _ => (Fintype.card Y : ℝ)⁻¹) ?_ ?_ ?_
  · simp [Fintype.card_ne_zero]
  · simp [Fintype.card_ne_zero]
  · intro x y
    simp [Game.μ, Game.total, h, mul_comm]

/-- The exact comparison certificate already proved for Ticket (thm:rate). -/
theorem ticket_comparison : Comparison Ticket.spec.game.toGame := by
  choose f g e using Ticket.ticket_summary.2.2
  exact ⟨Fin 2 × Bool, inferInstance, f, g, e⟩
end MIPStar.GapFormal
