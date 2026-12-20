import Connes.Dinur.TicketLoss
import Connes.Dinur.TicketPerfect
import Connes.Dinur.TicketMatch

/-! A uniform game in which every test is equality of two functions
of the local answer, indexed by the pair of questions. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65 Crown

theorem ticket_result : Phase3Weft.Result spec.game 121 101 12221 276 := by
  have ht : 0 < spec.played.total := by rw [spec.total,mass]; norm_num
  refine ⟨⟨ht,Nat.succ_pos _,Nat.succ_pos _⟩,rfl,rfl,rfl,rfl,
    spec.mass.trans mass,?_,co_one,q_bound,q_bound.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  intro e h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem ticket_summary :
    Phase3Weft.Result spec.game 121 101 12221 276 ∧
    (∀ x y, spec.game.toGame.w x y = 1) ∧
    (∀ x y, ∃ f g : I → K × Bool, ∀ a b,
      spec.game.toGame.V x y a b = true ↔ f a = g b) := by
  refine ⟨ticket_result,weight,?_⟩
  intro x y
  obtain ⟨u,rfl⟩ := spec.x.surjective x
  obtain ⟨v,rfl⟩ := spec.y.surjective y
  obtain ⟨f,g,e⟩ := matching u v
  refine ⟨f,g,fun a b => ?_⟩
  exact (spec.win u v a b).trans ((and_iff_right (pair_mem u v)).trans (e a b))

#print axioms ticket_result
#print axioms ticket_summary
end MIPStar.Connes.Dinur.Ticket
