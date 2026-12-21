import Connes.Cross.Transport
import Deprecated.Connes.Cross.Fixed

/-! Declarations formerly in `Connes.Cross.Transport` that no main theorem uses. -/

/-! A direction records the corner reached by one binary sign.
Transport uses a contraction on the right. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a b : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

namespace Scene

variable (F : Scene g)

variable {F} {p q : Pin w} {x y z : I} {i j : J}

theorem Direction.flip (t : F.Direction p x y a) :
    F.Direction (Cross.flip p) x y a := by
  intro i
  rw [Registers.flipped,L_neg]
  exact (t i).change_sign

theorem Direction.stays (h : F.Direction p x y a) (i : J) :
    Square.Close a (g.left (F.atPin y i) * L (g.u p) (F.corner x))
      (L (g.u p) (F.corner x)) := by
  apply Fixed.proj (g.left_proj _)
  exact h i

theorem Direction.transfer (h : F.Direction p x y a) :
    Square.Close (2*a+160*δ) (L (g.u p) (F.corner x)) (F.route p x (F.corner y)) := by
  have m := F.route_start x p
  have z := ((h.stays 1).lproj (g.left_proj (F.atPin y 0))).trans (h.stays 0)
  have t := F.route_finish p x y
  have j := (m.lproj (g.left_proj (F.atPin y 1))).lproj (g.left_proj (F.atPin y 0))
  have w := (z.symm.trans j).trans t
  exact w.mono (by linarith only)

theorem Direction.next (h : F.Direction p x y a) {u v : U d}
    (r : Fixed (L u (F.corner y)) b v) :
    Fixed (L u (L (g.u p) (F.corner x))) (2*a+160*δ+b+(2*a+160*δ)) v := by
  have z := F.route_norm p x (show Square.Close b _ _ from r)
  rw [route_L,route_L] at z
  exact Fixed.move z (h.transfer.L u)

theorem Direction.by_commute (h : F.Direction p x y a)
    (j : F.Direction q y z b) (f : F.Keeps p i)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Fixed (L (g.u q) (F.corner x)) (4*a+b+6656*δ) (F.axis z i) := by
  have m := h.next (j i)
  have t := F.on_corner x c
  rw [AtVec,L_mul,L_mul] at t
  have s := (m.move t).cancel (F.after x q (f.all z))
  exact s.mono (by have := g.nonneg; linarith)

end Scene
end
end MIPStar.Connes.Cross
