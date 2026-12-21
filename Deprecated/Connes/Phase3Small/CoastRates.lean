import Connes.Phase3Small.CoastRates
import Deprecated.Connes.Phase3Small.CoastLocal

/-! Declarations formerly in `Connes.Phase3Small.CoastRates` that no main theorem uses. -/

/-! The costs are in tenths of the initial amplitude. -/
namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Double (Test Slot)
open SwitchRow (row bitperm)
open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

theorem drift (i j : J) (b : I) (hd : 0 ≤ δ) :
    201/100 * Orbit.price i j b (858*δ) (33*δ) (1001*δ) ≤ ↑(speed i j b)*δ := by
  unfold Orbit.price speed
  split
  · unfold Orbit.initial; push_cast; linarith only [hd]
  split
  · unfold Orbit.brief Orbit.cost; push_cast; linarith only [hd]
  unfold Orbit.cost; push_cast; linarith only [hd]

theorem agree_ok (u v : Slot) (hd : 0 ≤ δ) :
    201/100 * Orbit.price (row (w.p.w.row u.1)) (w.p.w.col v.1) (bitperm v.2) (858*δ) (33*δ) (1001*δ)
      + 41/10*((radius (w:=w) r u v : ℝ)*δ) ≤ (matchCost (w:=w) r u v : ℝ)/10*δ := by
  unfold matchCost
  push_cast
  linarith only [drift (row (w.p.w.row u.1)) (w.p.w.col v.1) (bitperm v.2) hd]

theorem hit_ok (u v : Slot) (hd : 0 ≤ δ) :
    Orbit.drift (858*δ) (33*δ) (1001*δ) + 3*((radius (w:=w) r u v : ℝ)*δ) ≤
      (hitCost (w:=w) r u v : ℝ)/10*δ := by
  unfold hitCost Orbit.drift Orbit.cost
  push_cast
  linarith only [hd]

#print axioms agree_ok
#print axioms hit_ok
end
end MIPStar.Connes.Phase3Small.Coast
