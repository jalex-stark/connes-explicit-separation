import Deprecated.Connes.Phase3Small.Projection

/-! In a routed pair of classes, all except the designated pair of
completions violate the representative magic square. Sum the error
of all sixteen rectangles before inserting the payload projections. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Slot Test)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

theorem concentrate (P : Meter I d) (Q : Meter I k) (f g : I → Label)
    (a b : I) (hd : 0 ≤ δ)
    (bad : ∀ i j, f i = f a → g j = g b → ¬(i = a ∧ j = b) →
      size (P.P i * T * Q.P j) ≤ 6*δ) :
    Square.Close (96*δ) (P.P a * T * Q.P b) ((P.post f).P (f a) * T * (Q.post g).P (g b)) := by
  let A (i : I) := if i = a then P.P i else 0
  let B (j : I) := if j = b then Q.P j else 0
  let F (i : I) := if f i = f a then P.P i else 0
  let G (j : I) := if g j = g b then Q.P j else 0
  have step (i j : I) : Square.Close (6*δ) (A i*T*B j) (F i*T*G j) := by
    by_cases top : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := top
      simp only [A,B,F,G,if_pos rfl]
      exact (Square.Close.refl _).mono (by positivity)
    have t : A i*T*B j = 0 := by
      by_cases e : i = a
      · have q : j ≠ b := fun h => top ⟨e,h⟩
        rw [show B j = 0 from if_neg q,Matrix.mul_zero]
      · rw [show A i = 0 from if_neg e,Matrix.zero_mul,Matrix.zero_mul]
    rw [t,Square.Close,zero_sub,size_neg]
    unfold F G
    split <;> split
    · exact bad i j (by assumption) (by assumption) top
    all_goals simp [size]; positivity
  have z := Square.Close.sum (fun i => Square.Close.sum (step i))
  simp only [← Matrix.mul_sum,← Matrix.sum_mul] at z
  have a0 : ∑ i, A i = P.P a := by simp [A]
  have b0 : ∑ j, B j = Q.P b := by simp [B]
  rw [a0,b0] at z
  exact z.mono (by norm_num [I]; linarith)

namespace Middle
variable (s : Middle p c T δ) (r : p.Centers)

theorem complete (u v : Slot) (h : p.usable u v) :
    Square.Close (144*δ)
      (((s.magic r).p (p.w.row u.1)).P u.2 * T * ((s.magic r).q (p.w.col v.1)).P v.2)
      ((report (s.p u.1) (p.left u.1)).P (p.left u.1 u.2) *
        T * (report (s.q v.1) (p.right v.1)).P (p.right v.1 v.2)) := by
  let P := (s.p (r.x (p.w.row u.1))).post Prod.fst
  let Q := (s.q (r.y (p.w.col v.1))).post Prod.fst
  have t := concentrate (T:=T) P Q (p.left u.1) (p.right v.1) u.2 v.2 s.pos (by
    intro i j a b notboth
    have q : ¬p.cross u.1 v.1 i j := fun m => notboth (h.2 i j a b m)
    have k : 32*size (P.P i * T * Q.P j) ≤ 192*δ :=
      (s.magic r).test (p.w.row u.1) (p.w.col v.1) i j q
    linarith only [k])
  exact (t.trans (s.replace r u.1 v.1 u.2 v.2)).mono (by linarith)

#print axioms concentrate
#print axioms complete
end Middle
end
end MIPStar.Connes.Phase3Small
