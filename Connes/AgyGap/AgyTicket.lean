import Connes.Dinur.TicketGame
import Connes.AgyGap.FastFoldMeridian

/-! Upgrade the Dinur equality-check game (121x101 questions, 4x4 answers)
from b = 276 to b = 270 using FastFoldMeridian.growing (C = 455/100 at r = 123). -/
namespace MIPStar.Connes.AgyGap.AgyTicket
open Square Win Fold65 Phase3Gap AltPort Crown Finset Dinur.Ticket
noncomputable section
set_option maxRecDepth 8192

theorem q_bound : spec.game.qValue ≤ 1 - (1/2 : ℝ)^270 := by
  change spec.played.qValue ≤ 1 - tiny (2*123+24)
  apply spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d, k, _, _, ψ, L, R, unit, l, r, corr⟩ := Dilate.rectangular S
  let δ := tiny 123 / (2 * (273 / 20 : ℝ))
  have pos : 0 < δ := by unfold δ; have := tiny_pos 123; positivity
  let P : X → Obs d := fun x => ⟨L (spec.x x), l _⟩
  let Q : Y → Obs k := fun y => ⟨R (spec.y y), r _⟩
  have paid (x : X) (y : Y) : Energy.Budget ψ (P x) (Q y) (check x y) δ := by
    have bill := (Energy.charged spec S.corr_isProb (pair_mem x y)).trans
      (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.le) (by positivity))
    have cost : missProb spec.played S.corr (spec.x x) (spec.y y) ≤ δ^2 := by
      simpa only [one_mul] using
        Phase3Weft.scale_charge (A:=1) (B:=1) (N:=spec.pairs.length)
        (C:=273/20) (r:=123) (w:=24) (by norm_num) (by norm_num)
        (by rw [Dinur.Ticket.mass]; norm_num) bill
    apply le_trans _ cost
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    simp only [FiniteSpec.win, pair_mem, true_and]
    rw [show spec.test x y a b = check x y a b from rfl]
    split
    · rfl
    · exact corr _ _ a b
  apply FastFoldMeridian.growing (η:=2*(3*δ)) (Z:=ψ) _ unit
  · unfold δ
    exact le_of_eq (by ring)
  refine ⟨fun x => P (.inl x), fun y => Q (.inl y), by positivity, ?_⟩
  intro x y _
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  exact via_box pos.le paid x y

theorem ticket_result : Phase3Weft.Result spec.game 121 101 12221 270 := by
  have ht : 0 < spec.played.total := by rw [spec.total, Dinur.Ticket.mass]; norm_num
  refine ⟨⟨ht, Nat.succ_pos _, Nat.succ_pos _⟩, rfl, rfl, rfl, rfl,
    spec.mass.trans Dinur.Ticket.mass, ?_, co_one, q_bound, q_bound.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  intro e h
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem ticket_summary :
    Phase3Weft.Result spec.game 121 101 12221 270 ∧
    (∀ x y, spec.game.toGame.w x y = 1) ∧
    (∀ x y, ∃ f g : I → K × Bool, ∀ a b,
      spec.game.toGame.V x y a b = true ↔ f a = g b) := by
  refine ⟨ticket_result, weight, ?_⟩
  intro x y
  obtain ⟨u, rfl⟩ := spec.x.surjective x
  obtain ⟨v, rfl⟩ := spec.y.surjective y
  obtain ⟨f, g, e⟩ := matching u v
  refine ⟨f, g, fun a b => ?_⟩
  exact (spec.win u v a b).trans ((and_iff_right (pair_mem u v)).trans (e a b))

#print axioms ticket_result
#print axioms ticket_summary
end
end MIPStar.Connes.AgyGap.AgyTicket
