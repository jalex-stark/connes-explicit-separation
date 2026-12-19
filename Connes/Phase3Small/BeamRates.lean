import Connes.Phase3Small.BeamLocal

/-! The costs are in tenths of the initial amplitude. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix
open Double (Test Slot)

open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

def speed (x j : J) (a b : I) : ℕ :=
  if lo j b = 0 then
    if x = 0 then if a = 0 then 1400 else 4497 else 6906
  else if x = 0 then 4497 else if x = 1 ∨ lo j b = 0 then 9470 else 14072

def charge (u v : Slot) :=
  speed (row (w.p.w.row u.1)) (w.p.w.col v.1) u.2 (labels (w.p.w.col v.1) v.2)

def matchCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 41*radius (w:=w) r u v

def hitCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 30*radius (w:=w) r u v

theorem drift (i j : J) (a b : I) (hd : 0 ≤ δ) :
    201/100 * price i j a b (638*δ) (17*δ) (809*δ) ≤ ↑(speed i j a b)*δ := by
  unfold price speed
  split
  · split
    · split
      · unfold startCost short; push_cast; linarith only [hd]
      · unfold Orbit.initial; push_cast; linarith only [hd]
    unfold closeCost short; push_cast; linarith only [hd]
  unfold Orbit.price
  split
  · unfold Orbit.initial; push_cast; linarith only [hd]
  split
  · unfold Orbit.brief Orbit.cost; push_cast; linarith only [hd]
  unfold Orbit.cost; push_cast; linarith only [hd]

def scale (u v : Slot) (δ : ℝ) :=
  201/100 * price (row (w.p.w.row u.1)) (w.p.w.col v.1) u.2
    (labels (w.p.w.col v.1) v.2) (638*δ) (17*δ) (809*δ)

theorem scale_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ ≤ ↑(charge (w:=w) u v)*δ :=
  drift _ _ _ _ hd

theorem agree_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 41/10*((radius (w:=w) r u v : ℝ)*δ) ≤
      (matchCost (w:=w) r u v : ℝ)/10*δ := by
  unfold matchCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

theorem hit_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 3*((radius (w:=w) r u v : ℝ)*δ) ≤
      (hitCost (w:=w) r u v : ℝ)/10*δ := by
  unfold hitCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

structure Rates (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  nonneg : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), w.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ (hitCost (w:=w) r u v : ℝ)/10*δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close ((matchCost (w:=w) r u v : ℝ)/10*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

#print axioms agree_ok
#print axioms hit_ok
end
end MIPStar.Connes.Phase3Small.Beam
