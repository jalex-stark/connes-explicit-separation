import Deprecated.Connes.Phase3Small.SweepPrice
import Deprecated.Connes.Phase3Gap.BranchBits

/-! Use an unchanged column for the second mirror and the three labels
of the moved column to see one corner of the commutator. -/
namespace MIPStar.Connes.Phase3Gap.Glide
open Branch
open Square Matrix AltPort Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {z : Fin t → Fin m × J} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

theorem ordinary (u : Weft.Trial (play s c) T ε) (x : Fin l) (y : Fin m)
    (h : y ∈ c.choices (s.origin x)) (a b : I) (e : c.check (s.origin x) y a b = false) :
    32*size ((u.P x).P a*T*(u.Q (Fin.castAdd t y)).P b) ≤ ε :=
  u.test _ _ (s.known c x y h) a b ((old s c x y a b).trans ((s.compare c x y h a b).trans e))

theorem turn (u : Weft.Trial (play s c) T ε) (cert : ready s c z) (i : Fin t) :
    let f := (s.moved i).first
    let g := (s.moved i).last
    size (Phase3Weft.comm (u.P f.index) (u.P g.index) f.axis g.axis T)^2 ≤
      15^2*(ε/32)^2 := by
  let f := (s.moved i).first
  let g := (s.moved i).last
  let V := Fin.natAdd m i
  let W := Fin.castAdd t (z i).1
  have a : Square.Close (17*ε/192) (part (u.P f.index) f.axis true*T)
      (T*part (u.Q V) f.axis true) := by
    apply mirror true u.pos
    intro j k e
    apply u.test _ _ (s.used c _ i (by simp [Layout.uses,f])) j k
    rw [moved,split]
    apply Bool.eq_false_iff.mpr
    intro hs
    have hn := (Bool.and_eq_true _ _).mp hs |>.1
    apply e
    simpa [Face.test,f] using hn
  have b : Square.Close (17*ε/192) (part (u.P g.index) g.axis true*T)
      (T*part (u.Q W) (z i).2 true) := by
    apply mirror true u.pos
    intro j k e
    exact ordinary u _ _ (cert i).1 j k (Bool.eq_false_iff.mpr fun a => e ((cert i).2 _ _ a))
  have v : Square.Close (4*ε/32) (part (u.P g.index) g.axis true*(T*part (u.Q V) f.axis true))
      (T*part (u.Q V) f.axis true*part (u.Q V) g.axis true) := by
    apply restricted u.pos
    intro j k e r
    apply u.test _ _ (s.used c _ i (by simp [Layout.uses,g])) j k
    rw [moved,split]
    exact Bool.eq_false_iff.mpr fun h => r ((by
      have h' := (Bool.and_eq_true _ _).mp h |>.2
      simpa [Face.test,f,g,show sign k (s.moved i).first.axis = true from e] using h'))
  have h := Phase3Small.Sweep.turn (Tight.slim (u.P f.index) f.axis)
    (Tight.slim (u.P g.index) g.axis) (Tight.slim (u.Q V) g.axis)
    (part_proj (u.Q V) f.axis true) (part_proj (u.Q W) (z i).2 true)
    (by rw [Tight.slim_proj]; exact a : Square.Close (17*ε/192)
      ((Tight.slim (u.P f.index) f.axis).P true*T) (T*part (u.Q V) f.axis true))
    (by rw [Tight.slim_proj]; exact b : Square.Close (17*ε/192)
      ((Tight.slim (u.P g.index) g.axis).P true*T) (T*part (u.Q W) (z i).2 true))
    (by rw [Tight.slim_proj,Tight.slim_proj]; exact v : Square.Close (4*ε/32)
      ((Tight.slim (u.P g.index) g.axis).P true*(T*part (u.Q V) f.axis true))
      (T*part (u.Q V) f.axis true*(Tight.slim (u.Q V) g.axis).P true))
  simp only [Tight.slim_proj] at h
  dsimp only [Phase3Weft.comm,Phase3Weft.delta]
  exact h.trans (by linarith only [sq_nonneg ε])

end
end MIPStar.Connes.Phase3Gap.Glide
