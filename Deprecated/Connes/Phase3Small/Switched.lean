import Deprecated.Connes.Phase3Small.SwitchRow

namespace MIPStar.Connes.Phase3Small.SwitchRow
open Square Matrix
open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Mask.Deep w s) (r : w.p.Centers) (paths : w.Paths r)
  (h : Fits r) (l : Transfer (gauge s r h))

theorem rate_ok (hd : 0 ≤ δ) :
    drift (14*δ) δ (17*δ) + 3*(30*δ) ≤ 846*(29/50*δ) ∧
    drift (14*δ) δ (17*δ) + 5*(30*δ) ≤ 902*(29/50*δ) := by
  constructor <;> unfold drift Gauge.cost <;> linarith only [hd]

include t paths

def deliver : Mask.Rich w c l.state (29/50*δ) where
  a u := l.left (row (w.p.w.row u.1),u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (w.p.w.col v.1,bitperm v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) s.pos)
  nonneg := mul_nonneg (by norm_num) s.pos
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Transfer.left,Transfer.right,read_pull,read_pull]
    apply le_trans _ (rate_ok s.pos).1
    apply l.send _ _ (cross e.1.2) _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice,rectangle]
    exact Mask.local_bound t r paths u v e f g a b z
  agrees := by
    intro u v e f g eq x
    rw [marks_post _ f x,marks_post _ g x,Transfer.left,Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (rate_ok s.pos).2
    apply l.relay _ _ _ _ (cross e.1.2) true (mul_nonneg (by norm_num) s.pos)
    intro a b n
    rw [twice,twice,rectangle]
    apply Mask.local_bound t r paths u v e
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro good
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j good)).trans hj))

#print axioms deliver
end
end MIPStar.Connes.Phase3Small.SwitchRow
