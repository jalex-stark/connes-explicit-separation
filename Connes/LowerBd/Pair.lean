import Connes.LowerBd.Ternary
import Connes.LowerBd.Square

/-!
# Elementary small-alphabet prerequisites

These estimates rederive the two-question and one-answer exclusions using
only the public game definitions and the current package.
-/

namespace MIPStar.LowerBd
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable {F : Y → Row B H} {L : ℝ}
variable (P Q : Ledger F L A)

theorem pair_reply (u : H) (t : ℝ) (a c : A) (y : Y) (b : B)
    (h : P.fails u a y b ∨ Q.fails u c y b) :
    2*t*bil ((F y).op b) (P.row.op a u) (Q.row.op c u) ≤
      sq ((F y).op b) (P.row.op a u) + sq ((F y).op b) (Q.row.op c u) +
        t^2*(P.cost a y b + Q.cost c y b) := by
  have ht := (F y).pos b
  rcases h with h | h
  · rw [bil_symm ht]
    apply (young ht _ _ t).trans
    exact add_le_add (le_add_of_nonneg_left (sq_pos ht _))
      (mul_le_mul_of_nonneg_left ((P.amp_le h).trans
        (le_add_of_nonneg_right (Q.nn c y b))) (sq_nonneg t))
  · apply (young ht _ _ t).trans
    exact add_le_add (le_add_of_nonneg_right (sq_pos ht _))
      (mul_le_mul_of_nonneg_left ((Q.amp_le h).trans
        (le_add_of_nonneg_left (P.nn a y b))) (sq_nonneg t))

theorem pair_entry (u : H) (t : ℝ) (ho : Obstructs P Q Q u) (a c : A) :
    2*t*bil 1 (P.row.op a u) (Q.row.op c u) ≤
      sq 1 (P.row.op a u) + sq 1 (Q.row.op c u) + t^2*(P.debit a + Q.debit c) := by
  obtain ⟨y, hy⟩ := ho a c c
  have h := sum_le_sum (s := univ) fun b _ =>
    pair_reply P Q u t a c y b ((hy b).imp_right (fun e => e.elim id id))
  simp only [sum_add_distrib, ← mul_sum, sum_bil_op, sq_sum, (F y).total] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (P.one_question a y) (Q.one_question c y)) (sq_nonneg _)))

theorem pair_sum (u : H) (t : ℝ) (ho : Obstructs P Q Q u) (hu : sq 1 u = 1) :
    2*t ≤ 2*Fintype.card A + 2*Fintype.card A*t^2*L := by
  have h := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun c _ =>
    pair_entry P Q u t ho a c
  have eu : ∑ a, bil 1 (P.row.op a u) u = 1 := by
    simp_rw [bil_symm positive_one _ u]
    rw [bil_sum, P.row.sum_apply]
    exact hu
  simp only [sum_add_distrib, ← mul_sum, bil_sum, Q.row.sum_apply, eu, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  have hp := P.row.energy u
  have hq := Q.row.energy u
  rw [hu] at hp hq
  have m : 0 ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have d := mul_nonneg m (sq_nonneg t)
  linarith only [h, mul_le_mul_of_nonneg_left hp m, mul_le_mul_of_nonneg_left hq m,
    mul_le_mul_of_nonneg_left P.debit_le d, mul_le_mul_of_nonneg_left Q.debit_le d]

theorem pair_cost (u : H) (hu : sq 1 u = 1) (ho : Obstructs P Q Q u) [Nonempty A] :
    1 ≤ 4*(Fintype.card A : ℝ)^2*L := by
  have hp : 0 < (Fintype.card A : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [pair_sum P Q u (2*Fintype.card A) ho hu]

variable {G : Game X Y A B} {W : ℝ}

/-- Two questions of arbitrary answer width, without assuming projective measurements. -/
theorem pair_gap (hw : Scale G W) [Nonempty A] {x z : X} (hx : ThreeRows x z z) :
    Winner G ∨ G.coValue ≤ 1 - 1/(4*(Fintype.card A : ℝ)^2*W) := by
  by_cases hn : Winner G
  · exact .inl hn
  right
  have hp : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hm : 1 ≤ 4*(Fintype.card A : ℝ)^2*W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 4) (one_le_pow₀ hp)) hw.one
  by_cases ht : G.total = 0
  · rw [no_weight ht]
    exact sub_nonneg.mpr (div_le_self zero_le_one hm)
  apply uniform_loss hm
  intro E _ _ _ T
  rw [mul_assoc]
  exact pair_cost _ _ T.ψ (unit_sq T)
    (account_obstruction T (literal G x) (literal G z) (literal G z) hw ht hn hx)

/-- The small question bound, specialized to a perfect commuting value. -/
theorem pair_winner {m : ℕ} {G : Game (Fin m) Y A B}
    (hw : Scale G W) (hc : G.coValue = 1) (hm : m ≤ 2) : Winner G := by
  obtain ⟨hx, _, ha, _⟩ := inhabited_of_perfect hc
  haveI : Nonempty A := ha
  obtain ⟨x, he⟩ := cover_fin (Fin.pos_iff_nonempty.mpr hx) hm
  have hxz : ThreeRows (x 0) (x 1) (x 1) := by
    intro t
    obtain ⟨i, rfl⟩ := he t
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl <;> simp
  apply perfect_of_uniform_loss _ hc (pair_gap hw hxz)
  have hp : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)) hw.one

end
end MIPStar.LowerBd
