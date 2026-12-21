import Deprecated.Connes.Phase3Small.CoastRates

namespace MIPStar.Connes.Phase3Small.Coast
open SwitchRow (row bitperm cross rectangle)
open Square Matrix
open Grain (Profile Fits gauge)
open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ) (t : Mask.Deep w s) (r : w.p.Centers) (paths : w.Paths r)
  (h : Grain.Fits r) (l : Orbit.Transfer (Grain.gauge p hd r h))

include t paths

def deliver : Rates (w:=w) r c l.state δ where
  a u := l.left (row (w.p.w.row u.1),u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (w.p.w.col v.1,bitperm v.2) ((s.q v.1).post Prod.snd)
  nonneg := hd
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (hit_ok (w:=w) r u v hd)
    apply l.send _ _ (cross e.1.2) _ _ a b (mul_nonneg (Nat.cast_nonneg _) hd)
    rw [twice,twice,rectangle]
    exact local_bound p hd t r paths h u v e f g a b z
  agrees := by
    intro u v e f g eq x
    rw [marks_post _ f x,marks_post _ g x,Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (agree_ok (w:=w) r u v hd)
    apply l.priced _ _ _ _ (cross e.1.2) true (mul_nonneg (Nat.cast_nonneg _) hd)
    intro a b n
    rw [twice,twice,rectangle]
    apply local_bound p hd t r paths h u v e
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro good
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j good)).trans hj))

#print axioms deliver
end
end MIPStar.Connes.Phase3Small.Coast
