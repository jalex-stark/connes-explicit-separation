import Connes.Phase3Gap.Shortcut

/-! Each corner is transported using a direct comparison with
Bob's shift in all four Fourier coefficients. -/
namespace MIPStar.Connes.Phase3Gap.Shortcut
open Square Matrix Win Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (g : Sharp T ε)

theorem diagonal (j : J) :
    Square.Close (3*ε) (L (g.u 1 j) (L (g.u 0 j) T)) (R (g.v 1 j) (L (g.u 0 j) T)) := by
  have e := (g.mate 1 j).comp (g.mate 0 j)
  rw [Step,Square.L_mul,show g.v 1 j*g.v 0 j=g.v 0 j*g.v 1 j from Obs.spin_comm _ _ _,Square.R_mul] at e
  exact (e.trans ((Square.Close.symm (g.mate 0 j)).R (g.v 1 j))).mono (by linarith)

theorem other {j m : J} (c : j ≠ m) :
    Square.Close (8*ε) (L (g.u 1 j) (L (g.u 0 m) T)) (-(R (g.v 1 j) (L (g.u 0 m) T))) := by
  obtain ⟨r,a,b⟩ := (show ∀ j m : J, ∃ r : J, j ≠ r ∧ r ≠ m by decide) j m
  have e := Square.Close.L (eight g a b c) (g.u 0 m)
  rw [← Square.L_mul,← mul_assoc,← mul_assoc, Obs.row_sq,one_mul,Square.L_mul,Square.LR,Square.R_neg] at e
  exact e

def rate (j m : J) : ℝ := if j = m then 3 else 8

theorem term (j m : J) (t : I) :
    Square.Close (rate j m*ε)
      (pm (ch t m) • L (g.u 1 j) (L (g.u 0 m) T))
      (pm (ch (plus (move j) t) m) • R (g.v 1 j) (L (g.u 0 m) T)) := by
  have w : pm (ch (plus (move j) t) m) =
      pm (ch t m) * pm (ch (move j) m) := by
    rw [← ch_plus,pm_xor,mul_comm]
  have h := (show ∀ j m, ch (move j) m = decide (j ≠ m) by decide) j m
  by_cases p : j = m
  · subst m
    rw [w,h,show decide (j ≠ j) = false by simp,show pm false = 1 from rfl,mul_one,rate,if_pos rfl]
    exact (diagonal g j).pm (ch t j)
  · rw [w,h,decide_eq_true p,rate,if_neg p,← smul_smul,show pm true = -1 by rfl,neg_one_smul]
    exact (other g p).pm (ch t m)

theorem forward (j : J) (t : I) :
    Step (5*ε) (g.atC t) (g.atC (plus (move j) t)) (g.F (move j)) (g.B (move j)) := by
  rw [Step,Sharp.F,Obs.shift_move,Sharp.B_move]
  apply close_four
  rw [Sharp.atC,Sharp.atC,L,R,← Matrix.mul_smul,
    ← Matrix.smul_mul (4:ℂ) ((g.p 0).E (plus (move j) t) * T),
    Obs.expand_apply,Obs.expand_apply, Matrix.mul_add,Matrix.add_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Fin.sum_univ_three]
  have h := Square.Close.add (g.mate 1 j)
    (((term g j 0 t).add (term g j 1 t)).add (term g j 2 t))
  apply h.mono
  fin_cases j
  · change ε+(3*ε+8*ε+8*ε) ≤ 4*(5*ε)
    linarith
  · change ε+(8*ε+3*ε+8*ε) ≤ 4*(5*ε)
    linarith
  · change ε+(8*ε+8*ε+3*ε) ≤ 4*(5*ε)
    linarith

theorem shift (i t : I) :
    Step (5*ε) (g.atC t) (g.atC (plus i t)) (g.F i) (g.B i) := by
  have h : i = 0 ∨ ∃ j : J, i = move j := (show ∀ i, i = 0 ∨ ∃ j : J, i = move j by decide) i
  rcases h with rfl | ⟨j,rfl⟩
  · rw [plus_flip,plus_zero,Sharp.F_zero,show g.B 0 = 1 from rfl]
    exact (Step.one _).mono (by linarith only [g.pos])
  · exact forward g j t

#print axioms shift
end
end MIPStar.Connes.Phase3Gap.Shortcut
