import Connes.GapFormal.Tables
import Connes.Dinur.TicketGame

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

/-- Independent powers of the actual Ticket CGame, with no arithmetic hypotheses (thm:rate). -/
theorem ticket_repetition (h : ℕ) (hh : 0 < h) :
    (powerTable Ticket.spec.game (2*h)).coValue = 1 ∧
    (powerTable Ticket.spec.game (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*(1/2)^276/9)) := by
  letI : Nonempty (Fin Ticket.spec.game.nX) := inferInstanceAs (Nonempty (Fin 121))
  letI : Nonempty (Fin Ticket.spec.game.nY) := inferInstanceAs (Nonempty (Fin 101))
  letI : Nonempty (Fin Ticket.spec.game.nA) := inferInstanceAs (Nonempty (Fin 4))
  letI : Nonempty (Fin Ticket.spec.game.nB) := inferInstanceAs (Nonempty (Fin 4))
  have corr := uniform_correlation Ticket.spec.game.toGame Ticket.ticket_summary.2.1
  have H := correlated_table Ticket.spec.game ticket_comparison corr le_rfl zero_lt_one
    (by positivity : (0:ℝ) ≤ (1/2)^276) Ticket.q_bound Ticket.co_one hh
  simp only [sub_zero, div_one, show (3:ℝ)*(1+2)=9 by norm_num] at H
  exact H

/-- The numerical substitution in Dinur/Power.lean, now for the actual CGame. Its finite value is
at most 2^(-32), a fortiori below one half (thm:rate). -/
theorem ticket_large :
    (powerTable Ticket.spec.game (2^284)).coValue = 1 ∧
    (powerTable Ticket.spec.game (2^284)).qValue ≤ (1/2:ℝ)^32 := by
  have h := ticket_repetition (2^283) (by positivity)
  rw [← pow_succ', Nat.cast_pow, Nat.cast_ofNat, ← pow_succ'] at h
  refine ⟨h.1,h.2.trans ?_⟩
  linarith only [Power.ticket_rate]

#print axioms ticket_comparison
#print axioms ticket_repetition
#print axioms ticket_large
end MIPStar.GapFormal
