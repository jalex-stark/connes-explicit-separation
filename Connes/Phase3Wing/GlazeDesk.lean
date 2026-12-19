import Connes.Phase3Wing.GlazeJoint
import Connes.Phase3Small.TiltBound

/-! A common statement for standard, spur, and tilted comparison paths.
The cost of a two-rectangle comparison is charged once. -/
namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix AltPort Finset Phase3Small
open Double (Test Slot)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test} {r : w.p.Centers}

structure Ticket where
  hitCost : Slot → Slot → ℕ
  matchCost : Slot → Slot → ℕ
  jointCost : Slot → Slot → ℕ

def standard (r : w.p.Centers) : Ticket :=
  ⟨Beam.hitCost (w:=w) r, Beam.matchCost (w:=w) r, cost (w:=w) r⟩

def tilted (r : w.p.Centers) : Ticket :=
  ⟨Beam.Tilted.hitCost (w:=w) r, Beam.Tilted.matchCost (w:=w) r,
    fun u v => 10*Beam.charge (w:=w) u v + 29*(Beam.Tilted.radius (w:=w) r u v + 37)⟩

structure Desk (w : Mask) (R : Ticket) (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  nonneg : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), w.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ (R.hitCost u v : ℝ)/10*δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close ((R.matchCost u v : ℝ)/10*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)
  joint : ∀ u v, w.usable u v → ∀ (f : Bits) (g : Bool → Bits),
    (∀ i j, g (f i) j = true → c u v i j = false) →
    size (band ((a u).post f) ((b v).post (g true)) ((b v).post (g false)) T) ≤
      (R.jointCost u v:ℝ)/10*δ

def Desk.of_rates (D : Beam.Rates (w:=w) r c T δ) (hj : Joint D) :
    Desk w (standard (w:=w) r) c T δ :=
  ⟨D.a,D.b,D.nonneg,D.hit,D.agrees,hj⟩

#print axioms Desk.of_rates
end
end MIPStar.Connes.Phase3Wing.Glaze
