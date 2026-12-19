import Connes.Phase3Small.Zig

/-! Fourier expansion of a corner under either noninitial row. The
identity, the parallel column and the two crossed columns cost
1, 3, 8 and 8, respectively, before division by four. -/
namespace MIPStar.Connes.Phase3Small.Snap
open Square Matrix AltPort
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (g : Snap T ε)

def atC (a : I) := (g.p 0).E a * T

def charge (j m : J) := if j = m then (3:ℝ) else 8

theorem term (i : J) (hi : i ≠ 0) (j : J) (a : I) (m : J) :
    Square.Close (charge j m * ε)
      (pm (ch a m) • L (g.u i j) (L (g.u 0 m) T))
      (pm (ch (plus (move j) a) m) • L (g.u 0 m) (R (g.v i j) T)) := by
  have w : Square.Close (charge j m * ε) (L (g.u i j) (L (g.u 0 m) T))
      (pm (ch (move j) m) • L (g.u 0 m) (R (g.v i j) T)) := by
    rw [(by decide : ∀ j m, ch (move j) m = decide (j ≠ m)) j m,charge]
    by_cases h : j=m
    · subst m
      simp only [ne_eq,not_true_eq_false,decide_false,
        show pm false = 1 from rfl,one_smul]
      exact g.parallel i j
    rw [if_neg h,decide_eq_true h]
    exact g.crossed hi h
  have v := w.pm (ch a m)
  rw [smul_smul,mul_comm (pm _) (pm _),← pm_xor,ch_plus] at v
  exact v

theorem relay (i : J) (hi : i ≠ 0) (j : J) (a : I) :
    Step (5*ε) (g.atC a) (g.atC (plus (move j) a)) (g.u i j) (g.v i j) := by
  apply close_four
  rw [atC,atC,L,R,Matrix.mul_assoc _ T,← Matrix.mul_smul,Obs.expand_apply,Obs.expand_apply]
  rw [Matrix.mul_add,Matrix.mul_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Matrix.mul_smul]
  have h := (Square.Close.add (g.mate i j) (((g.term i hi j a 0).add
    (g.term i hi j a 1)).add (g.term i hi j a 2)))
  exact h.mono (by fin_cases j <;> simp +decide [charge] <;> linarith only)

abbrev F (i : I) := (g.p 1).shift i
def B (i : I) : U k := ![1,g.v 1 0,g.v 1 2,g.v 1 1] i

theorem B_move (m : J) : g.B (move m) = g.v 1 m := by fin_cases m <;> rfl
theorem F_mul (i j : I) : g.F i * g.F j = g.F (plus i j) := (g.p 1).shift_mul i j
theorem F_zero : g.F 0 = 1 := (g.p 1).shift_zero
theorem F_inv (i : I) : (g.F i)⁻¹ = g.F i := (g.p 1).shift_inv i

theorem shift_step (i j : I) :
    Step (5*ε) (g.atC j) (g.atC (plus i j)) (g.F i) (g.B i) := by
  rcases (by decide : ∀ i : I, i=0 ∨ ∃ m, i=move m) i with rfl|⟨m,rfl⟩
  · rw [plus_flip,plus_zero,g.F_zero,show g.B 0 = 1 from rfl]
    exact (Step.one _).mono (by linarith only [g.pos])
  rw [g.B_move,F,Obs.shift_move]
  exact g.relay 1 (by decide) m j

theorem to_zero (i : I) : Step (5*ε) (g.atC i) (g.atC 0) (g.F i) (g.B i) := by
  simpa only [plus_self] using g.shift_step i i

theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + 5*ε := by
  have h := Square.Close.bound (g.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

#print axioms relay
#print axioms shift_step
#print axioms size_le
end
end MIPStar.Connes.Phase3Small.Snap
