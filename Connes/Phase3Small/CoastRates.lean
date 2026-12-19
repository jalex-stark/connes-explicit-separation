import Connes.Phase3Small.CoastLocal

/-! The costs are in tenths of the initial amplitude. -/
namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Double (Test Slot)
open SwitchRow (row bitperm)
open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

def speed (i j : J) (b : I) : ℕ :=
  if i=0 then 6116 else if i=1 ∨ lo j b = 0 then 12904 else 18598

def matchCost (u v : Slot) : ℕ :=
  10*speed (row (w.p.w.row u.1)) (w.p.w.col v.1) (bitperm v.2) + 41*radius (w:=w) r u v

def hitCost (u v : Slot) : ℕ := 185980 + 30*radius (w:=w) r u v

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
end MIPStar.Connes.Phase3Small.Coast
