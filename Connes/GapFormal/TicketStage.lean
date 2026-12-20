import Connes.GapFormal.Games
import Connes.GapFormal.Start
import Connes.Dinur.TicketGame

/- Adapted from the draft Dinur/BridgeJoin/TicketPower.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! ticketpremise.tex and schedules.tex, sec:schedules. Apply the finite soundness theorem to the
privately verified Ticket input. The old measurements need not be projective. -/

open BridgeFiber
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

namespace Start
open Ticket

/-- Instantiate the initial power on Ticket with the verified comparison and no extra test
(sec:schedules). -/
theorem ticket_stage :
    ∃ (p : Encoding (dims (Fin 121)) (ZMod 2)) (q : Encoding (dims (Fin 101)) (ZMod 2))
      (T : Trial (Fin 121) (Fin 101) (Fin 4) (Fin 4) (Fin 2 × Bool)),
      (∀ x y a b, spec.game.toGame.V x y a b = true ↔ T.left x y a = T.right x y b) ∧
      (∀ x y a b, T.extra x y a b = true) ∧
      (powered p.code q.code T).qValue < 4342/1000000 := by
  obtain ⟨p⟩ := exists_encoding (X := Fin 121) (by simp)
  obtain ⟨q⟩ := exists_encoding (X := Fin 101) (by simp)
  have h :
      ∀ (x : Fin 121) (y : Fin 101), ∃ f g : Fin 4 → Fin 2 × Bool, ∀ a b,
        spec.game.toGame.V x y a b = true ↔ f a = g b := ticket_summary.2.2
  choose f g hfg using h
  let T : Trial (Fin 121) (Fin 101) (Fin 4) (Fin 4) (Fin 2 × Bool) :=
    ⟨f, g, fun _ _ _ _ => true⟩
  have ht := MIPStar.Connes.Amplify.nonzero_of_perfect (A:=Fin 4) (B:=Fin 4)
    spec.game.toGame co_one
  exact ⟨p,q,T,hfg,fun _ _ _ _ => rfl,
    first (X:=Fin 121) (Y:=Fin 101) (A:=Fin 4) (B:=Fin 4) spec.game.toGame ht q_bound p q T hfg⟩

#print axioms ticket_stage
end Start
end MIPStar.GapFormal.Affine
