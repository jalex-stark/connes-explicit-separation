import Connes.Phase3Small.Schedule

namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers) {τ : Tier}
    (f₀ : Fits r τ) (l : Transfer (s.gauge r f₀))

def weighted : Rich p c l.state (τ.ratio*δ) where
  a u := l.left (p.w.row u.1,u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (p.w.col v.1,v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) (mul_nonneg τ.pos s.pos)
  nonneg := mul_nonneg τ.pos s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Transfer.left,Transfer.right,read_pull,read_pull]
    apply le_trans _ (τ.rate_ok s.pos).1
    apply l.send _ _ h.1.2 _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    exact s.local_bound r u v h f g a b z
  agrees := by
    intro u v h f g eq x
    rw [marks_post _ f x, marks_post _ g x,Transfer.left,Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (τ.rate_ok s.pos).2
    apply l.relay _ _ _ _ h.1.2 true (mul_nonneg (by norm_num) s.pos)
    intro a b n
    rw [twice,twice]
    apply s.local_bound r u v h
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro t
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j t)).trans hj))

#print axioms weighted
end Aligned
end
end MIPStar.Connes.Phase3Small
