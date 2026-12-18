module

public import Connes.WideStripe

@[expose] public section
/-! DUO §1. Compare any non-initial row with the basic shift, on an
individual coordinate. Negative columns reverse the third sign. -/
namespace MIPStar.Connes.Wide
open Square Matrix ThomGame.Analysis
open Win (sign colsign gray)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

theorem restrict {u v : U d} {η : ℝ} (h : AtVec T η u v) (i : I) :
    AtVec (g.atC i) (η+2*ε) u v := by
  apply close_four
  rw [Magic.atC,L,L,← Matrix.mul_smul,Obs.expand_apply,← Matrix.mul_smul,Obs.expand_apply,
    Matrix.mul_add,Matrix.mul_add,Matrix.mul_sum,Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  have q (m : J) : Close (η+2*ε)
      (pm (ch i m) • L u (L (g.u 0 m) T))
      (pm (ch i m) • L v (L (g.u 0 m) T)) := by
    rw [← Square.L_mul,← Square.L_mul]
    exact Close.pm (h.right (g.mate 0 m)) _
  exact (Close.add h (Close.sum q)).mono (by
    rw [Fintype.card_fin]; norm_num; linarith only [g.pos])

theorem last (j : J) :
    AtVec T (3*ε) (g.u 2 j) (twist (decide (j=2)) (g.u 1 j * g.u 0 j)) := by
  have m := (g.mate 1 j).comp (g.mate 0 j)
  unfold Magic.v at m
  rw [← Obs.col_comm,Obs.col_mul] at m
  by_cases e : j = 2
  · rw [ite_eq_left e] at m
    have h := Close.neg m
    rw [R_neg,neg_neg,← L_neg] at h
    have w : Step (ε+ε) T T (-(g.u 1 j*g.u 0 j)) (g.v 2 j) := h
    rw [decide_eq_true e]
    exact ((g.mate 2 j).same w).mono (by linarith)
  · rw [ite_eq_right e] at m
    rw [decide_eq_false e]
    exact ((g.mate 2 j).same m).mono (by linarith)

def phase (x j : J) (i : I) :=
  if x=1 then false else decide (j=2) ^^ ch i j

theorem sign_rule : ∀ x j a b, x ≠ 0 → sign a j = colsign b j x →
    (phase x j (lo j b) ^^ sign a j) = sign b 1 := by decide

theorem diag (i : I) (j : J) :
    L (g.u 0 j) (g.atC i) = pm (ch i j) • g.atC i := by
  have w : (g.u 0 j).val * (g.p 0).P (gray i) =
      pm (ch i j) • (g.p 0).P (gray i) := (g.p 0).at_right (fun a => pm (sign a j)) (gray i)
  rw [L,Magic.atC,Obs.E,← Matrix.mul_assoc,w,Matrix.smul_mul]

theorem cell (x : J) (hx : x ≠ 0) (j : J) (i : I) :
    Close (5*ε) (L (g.F (move j)) (g.atC i))
      (pm (phase x j i) • L (g.u x j) (g.atC i)) := by
  rw [Magic.F,Obs.shift_move]
  rcases ((by decide : ∀ x : J, x≠0 → x=1 ∨ x=2) x hx) with rfl | rfl
  · rw [show pm (phase 1 j i) = 1 from rfl,one_smul]
    exact (Close.refl _).mono (by linarith only [g.pos])
  have h := restrict g (last g j) i
  rw [AtVec,L_twist,Square.L_mul,diag,L,L,Matrix.mul_smul,smul_smul,← pm_xor] at h
  have t := h.symm.pm (decide (j=2) ^^ ch i j)
  rw [smul_smul,pm_sq,one_smul] at t
  exact t.mono (by linarith)

#print axioms cell
end
end MIPStar.Connes.Wide
