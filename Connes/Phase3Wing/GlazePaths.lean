import Connes.Phase3Wing.GlazeDesk
import Connes.Phase3Small.SpurBound

/-! The sum-of-two comparison works with all three paths since it needs
only the corresponding estimate on the undivided outer rectangle. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix AltPort Finset Phase3Small
open Double (Test Slot)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (p : Beam.Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (h : Beam.Fits r)
    (l : Orbit.Transfer (Beam.inner p hd r h)) (eff : Beam.Efficient l)

def standard_desk (paths : w.Paths r) : Desk w (standard (w:=w) r) c l.state δ :=
  Desk.of_rates _ (joint p hd t r paths h l eff)

def spur_desk (paths : Spur.Paths w r) : Desk w (standard (w:=w) r) c l.state δ := by
  refine Desk.of_rates (Beam.via_deliver p hd t r paths h l eff) ?_
  intro u v e f g bad
  exact joint_at p hd t r h l eff u v e _ (Beam.via_exact_pair p hd t r paths h u v e) f g bad

def tilt_desk (paths : Tilt.Paths w r) : Desk w (tilted (w:=w) r) c l.state δ := by
  let D := Beam.Tilted.via_deliver p hd t r paths h l eff
  refine ⟨D.a,D.b,D.nonneg,D.hit,D.agrees,?_⟩
  intro u v e f g bad
  exact joint_at p hd t r h l eff u v e _ (Beam.Tilted.via_exact_pair p hd t r paths h u v e) f g bad

#print axioms standard_desk
#print axioms spur_desk
#print axioms tilt_desk
end
end MIPStar.Connes.Phase3Wing.Glaze
