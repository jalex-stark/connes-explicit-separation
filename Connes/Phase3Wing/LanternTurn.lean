import Connes.Phase3Wing.LanternPrepare
import Connes.Phase3Wing.LanternWalsh

/-! The right translation has two lifts. Row zero fixes the seed, so
Bob's column identity passes from row one to row two at the local price. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small
open Win (sign gray)
open Wide (lo hi)
open Nine (factor times)
open Phase3Small.Flow (base target)
open Phase3Small.Shift (start cell)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

def index (j : J) (b : I) : J :=
  if lo j b = 0 then sep (lo j b) (hi j b) else (![0,0,2,1] : I → J) (lo j b)

theorem move_index : ∀ j b, lo j b ≠ 0 → move (index j b) = lo j b := by decide
theorem index_ne : ∀ j b, index j b ≠ j := by decide
theorem sep_ne : ∀ j b, sep (lo j b) (hi j b) ≠ j := by decide

def extra (x m : J) := if x = 2 then 2*tip r m else 0
def phase (x m : J) := if x = 2 then Snap.odd m else false

theorem zero (m : J) : Square.Close (2*tip r m) (R (g.v 0 m) (start g)) (start g) := by
  have h := (Square.Close.symm (r.mate 0 m)).lproj ((g.p 0).Eproj 0)
  have w : (g.p 0).E 0 * (g.u 0 m).val = pm (sign (gray 0) m) • (g.p 0).E 0 :=
    (g.p 0).at_left _ _
  rw [L,R,← Matrix.mul_assoc,← Matrix.mul_assoc,w,
    (by decide : ∀ j, sign (gray 0) j = false) m,show pm false = 1 from rfl,one_smul] at h
  exact h.mono (by unfold tip; linarith)

theorem second (m : J) :
    Square.Close (2*tip r m) (R (g.v 1 m) (start g)) (pm (Snap.odd m) • R (g.v 2 m) (start g)) := by
  have h : Square.Close (2*tip r m) (R (g.v 2 m) (R (g.v 0 m) (start g)))
      (R (g.v 2 m) (start g)) := (zero r m).right _
  rw [← R_mul,g.col (show Snap.Third 0 2 1 by decide),Snap.act] at h
  have w := h.pm (Snap.odd m)
  rwa [smul_smul,pm_sq,one_smul] at w

theorem shift (x m : J) (hx : x ≠ 0) :
    Square.Close (lane r m + extra r x m) (R (g.B (move m)) (start g))
      (pm (phase x m) • L (g.u x m) (g.atC (move m))) := by
  have h := Square.Close.symm (relay r x hx m (move m))
  rw [plus_self] at h
  rw [g.B_move]
  rcases ((by decide : ∀ x : J, x≠0 → x=1 ∨ x=2) x hx) with rfl|rfl
  · rw [phase,extra,if_neg (by decide : (1:J) ≠ 2),if_neg (by decide : (1:J) ≠ 2),add_zero,show pm false = 1 from rfl,one_smul]
    exact h
  rw [phase,extra,if_pos rfl,if_pos rfl,add_comm]
  exact (second r m).trans (h.pm _)

def rightFee (x j : J) (b : I) :=
  lane r (index j b) + extra r x (index j b) + prep r j b

structure Moves (r : Gauge g A B C) (p : Sector.Peak r.ρ) where
  left : J → I → U d
  right : J → I → U k
  initial : ∀ a, left 0 a = g.F (gray a)
  alice : ∀ x, x ≠ 0 → ∀ a, Square.Close (aliceFee r p) ((left x a).val * start g)
    ((2:ℂ) • (target g x a * start g))
  stay : ∀ j b, lo j b = 0 → Square.Close (prep r j b) (start g * (right j b).val)
    (factor • (base g j b * cell g j b))
  turn : ∀ x, x ≠ 0 → ∀ j b, lo j b ≠ 0 →
    Square.Close (rightFee r x j b) (start g * (right j b).val)
      (factor • (pm (phase x (index j b)) • L (g.u x (index j b)) (base g j b * cell g j b)))

end
end MIPStar.Connes.Phase3Wing.Lantern
