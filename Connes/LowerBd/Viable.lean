import Connes.LowerBd.Ternary

/-!
# A Bob reply that can be extended at each row

A reply of positive limiting marginal must have a winning partner
on every incident edge. The proof below gives a direct finite loss bound.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {G : Game X Y A B} {W : ℝ} {p : Corr X Y A B}

/-- A reply has some compatible Alice answer on every row, one at a time. -/
def Viable (G : Game X Y A B) (y : Y) (b : B) := ∀ x, ∃ a, ¬ Bad G x y a b

/-- Aggregate all losses involving one specific Bob question and answer. -/
def charge (G : Game X Y A B) (W : ℝ) (p : Corr X Y A B) (y : Y) (b : B) :=
  ∑ x, ∑ a, fee G W p x a y b

theorem charge_nonneg (hw : Scale G W) (hp : p.IsProb) (y : Y) (b : B) :
    0 ≤ charge G W p y b :=
  sum_nonneg fun x _ => sum_nonneg fun a _ => fee_nonneg hw hp x a y b

theorem charge_le (hw : Scale G W) (hp : p.IsProb) :
    ∑ y, ∑ b, charge G W p y b ≤ W * (1 - G.winProb p) := by
  unfold charge
  apply le_trans _ (fees_total hw hp)
  apply le_of_eq
  rw [show (∑ y, ∑ b, ∑ x, ∑ a, fee G W p x a y b) =
      ∑ y, ∑ x, ∑ a, ∑ b, fee G W p x a y b from ?_, sum_comm]
  · exact sum_congr rfl fun x _ => sum_comm
  · apply sum_congr rfl
    intro y _
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : CoStrategy X Y A B H)

omit [Fintype X] [Fintype Y] in
theorem marginal (x : X) (y : Y) (b : B) :
    ∑ a, S.corr x y a b = sq (S.bob y b) S.ψ := by
  change ∑ a, sq (S.alice x a * S.bob y b) S.ψ = _
  rw [sq_sum, ← sum_mul, S.alice_sum, one_mul]

theorem marginal_le (hw : Scale G W) {y : Y} {b : B} (h : ¬ Viable G y b) :
    sq (S.bob y b) S.ψ ≤ charge G W S.corr y b := by
  unfold Viable at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  rw [← marginal S x]
  refine (sum_le_sum fun a _ => (hx a).cover hw S.corr_isProb).trans ?_
  exact single_le_sum (fun t _ => sum_nonneg fun a _ =>
    fee_nonneg hw S.corr_isProb t a y b) (mem_univ x)

/-- This conclusion holds at a supremum. -/
theorem viable_of_perfect (hw : Scale G W) (hc : G.coValue = 1) (y : Y) :
    ∃ b, Viable G y b := by
  by_contra! hn
  suffices G.coValue ≤ 1 - 1/W by
    rw [hc] at this
    exact (sub_lt_self _ (one_div_pos.mpr hw.pos)).not_ge this
  apply uniform_loss hw.one
  intro E _ _ _ T
  have h := sum_le_sum (s := univ) fun b _ => marginal_le T hw (hn b)
  rw [sq_sum, T.bob_sum, unit_sq] at h
  apply h.trans
  apply le_trans _ (charge_le hw T.corr_isProb)
  exact single_le_sum (fun t _ => sum_nonneg fun b _ =>
    charge_nonneg hw T.corr_isProb t b) (mem_univ y)

/-- One answer forces a winner. -/
theorem solo_winner {n : ℕ} {G : Game X Y (Fin n) B} (hw : Scale G W)
    (hc : G.coValue = 1) (hn : n ≤ 1) : Winner G := by
  choose g hg using viable_of_perfect hw hc
  obtain ⟨a⟩ := (inhabited_of_perfect hc).2.2.1
  apply winner_of_safe (positive_total hc) (fun _ => a) g
  intro x y
  obtain ⟨c, he⟩ := hg y x
  have h : c = a := by omega
  rwa [h] at he

end
end MIPStar.LowerBd
