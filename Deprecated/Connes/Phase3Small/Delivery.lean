import Connes.Phase3Small.Delivery
import Deprecated.Connes.Phase3Small.CompleteClass

/-! Declarations formerly in `Connes.Phase3Small.Delivery` that no main theorem uses. -/

/-! The second transport only claims rejected rectangles for slot
pairs carrying unique-completion certificates. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Duo (Site)
open Mux (Meter)
open Double (Letter Slot Test Lift)
open Nine (read_pull twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

namespace Middle
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (s : Middle p c T δ) (r : p.Centers) (l : Lift (s.magic r))

/-- One bound for every payload comparison on a certified pair. -/
def inside : Delivered p c l.state (177510*δ) where
  a u := l.left (p.w.row u.1,u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (p.w.col v.1,v.2) ((s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u v h f g a b z
    rw [Lift.left,Lift.right,read_pull,read_pull]
    apply le_trans _ (show 920*(192*δ) + 6*(145*δ) ≤ 177510*δ by linarith)
    apply l.send _ _ h.1.2 _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    have t := (((s.complete r u v h).lproj
      (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
        (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
    apply t.trans
    have m := s.raw u v h f g a b z
    linarith only [m]

#print axioms inside
end Middle
end
end MIPStar.Connes.Phase3Small
