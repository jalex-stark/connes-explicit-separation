import Connes.Phase3Small.Outer

/-! Transfer just the designated crossing signs. No consistency condition
is imposed on a bit the site does not report. -/
namespace MIPStar.Connes.Phase3Small.Middle
open Square Matrix
open Duo (Site)
open Double (Test bitA bitB cut other separate)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}
  (s : Middle p c T δ) (r : p.Centers)

theorem link (u v : Site) (h : p.link u v) (b : Bool) :
    Square.Close (2*δ) ((cut (s.p u) (bitA (p.w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (p.w.col v) (p.w.row u))).P b) := by
  let f := bitA (p.w.col v)
  let g := bitB (p.w.col v) (p.w.row u)
  have m (i j : Bool) (e : i ≠ j) :
      size ((cut (s.p u) f).P i*T*(cut (s.q v) g).P j) ≤ δ := by
    rw [cut,cut,Nine.twice,Nine.twice]
    apply s.hit _ _ h.1
    intro a t ha ht
    rw [Frame.test,decide_eq_false_iff_not]
    rintro ⟨l,y,h₁,h₂,h₃,_⟩
    exact e (ha.symm.trans ((h.2.1 l _ h₁).symm.trans (h₃.trans ((h.2.2 y _ h₂).trans ht))))
  have x := m b (!b) (by cases b <;> decide)
  have y := m (!b) b (by cases b <;> decide)
  rw [other] at x y
  exact Nine.two_blocks x y

theorem along (u v : Site) (h : p.path u v) (b : Bool) :
    Square.Close (6*δ) ((cut (s.p u) (bitA (p.w.col v))).P b * T)
      (T * (cut (s.q v) (bitB (p.w.col v) (p.w.row u))).P b) := by
  obtain ⟨a,z,e,f,h₁,h₂,h₃⟩ := h
  have x := s.link u z h₁ b
  have y := s.link a z h₂ b
  have t := s.link a v h₃ b
  rw [f] at x
  rw [e,f] at y
  rw [e] at t
  exact ((x.trans y.symm).trans t).mono (by linarith)

/-- The nine central comparisons control the second transport. -/
def magic : Magic T (192*δ) where
  p i := (s.p (r.x i)).obs Prod.fst
  q j := (s.q (r.y j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  test i j a b h := by
    have t := s.along (r.x i) (r.y j) (r.cells i j) (bitA j a)
    rw [r.rx,r.cy] at t
    have v := separate _ _ (bitA j) (bitB j i) a b h t
    exact (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 32 by norm_num)).trans (by linarith)

#print axioms along
#print axioms magic
end
end MIPStar.Connes.Phase3Small.Middle
