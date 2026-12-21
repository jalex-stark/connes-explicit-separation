import Connes.Phase3Small.CoastReport
import Deprecated.Connes.Phase3Small.Coast

/-! Declarations formerly in `Connes.Phase3Small.CoastReport` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Duo (Site)
open Double (Test Slot)
open Mask (same_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Grain.Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : w.Paths r) (f : Grain.Fits r)

include q hd t z f

theorem move_left (u : Slot) :
    Square.Close ((lprice (w:=w) r u : ℝ)*δ)
      ((report (s.p (r.x (w.p.w.row u.1))) (w.left u.1)).P (w.left u.1 u.2) * T)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) * T) := by
  unfold lprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_left q hd r f u.1 u.2
  exact (Mask.move_left t r z u.1 u.2).mono (by push_cast; linarith)

theorem move_right (v : Slot) :
    Square.Close ((rprice (w:=w) r v : ℝ)*δ)
      (T * (report (s.q (r.y (w.p.w.col v.1))) (w.right v.1)).P (w.right v.1 v.2))
      (T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  unfold rprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_right q hd r f v.1 v.2
  exact (Mask.move_right t r z v.1 v.2).mono (by push_cast; linarith)

#print axioms move_left
#print axioms move_right
end
end MIPStar.Connes.Phase3Small.Coast
