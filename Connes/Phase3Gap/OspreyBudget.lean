import Connes.Phase3Wing.RayRelay
import Connes.Phase3Gap.DeskRates

/-! For D the upper row of the rate matrix is constant. This
allows the sharper transfer to be used on the second square too. -/
namespace MIPStar.Connes.Phase3Gap.Osprey
open Phase3Small Phase3Wing Square
open Phase3Wing.Lantern
open Wide (lo)
open Double (Test Slot)
open Mux (Meter)
open DPrice (row labels radius inner Fits rate support)
open Phase3Small.Beam (Profile)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
variable {d k : ℕ} {T : Rect d k} {ε δ A B C : ℝ} {g : Snap T ε}
    {w : Mask} (r : w.p.Centers)

def speed (x j : J) (a b : I) : ℕ :=
  if x = 0 then
    if lo j b = 0 ∧ a = 0 then 1107 else 3156
  else if lo j b = 0 then 5118 else if x = 1 then 6087 else 7673

theorem priced (G : Gauge g A B C) (p : Sector.Peak G.ρ)
    (hd : 0 ≤ δ) (a : center G = 495*δ) (b : top G = 51*δ)
    (e : ∀ i, tip G i = 17*δ) (x j : J) (u v : I) :
    2001/1000 * Ray.price G p x j u v ≤ ↑(speed x j u v)*δ := by
  simp only [Ray.price, speed, Ray.early, Ray.short, Ray.middleFee, Ray.narrow, Ray.remFee,
    closeFee, farFee, rightFee, extra, prep, aliceFee, lane, a,b,e]
  split_ifs <;> push_cast <;> linarith only [hd]

def charge (u v : Slot) :=
  speed (row (w.p.w.row u.1)) (w.p.w.col v.1) u.2 (labels (w.p.w.col v.1) v.2)

def matchCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 41*radius (w:=w) r u v

def hitCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 30*radius (w:=w) r u v

variable {c : Test} {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ)
    (h : Fits r) (q : Sector.Peak (inner p hd r h).ρ)

theorem tip_eq (i : J) : tip (inner p hd r h) i = 17*δ := by
  change (↑(rate 0 i) * δ) / 2 = _
  rw [show rate 0 i = 34 from (by decide : ∀ i, rate 0 i = 34) i]
  push_cast
  ring

theorem fine : Fine (inner p hd r h) := by
  intro j b
  exact support p hd r h 0 j b

theorem bill (i j : J) (u v : I) :
    2001/1000 * Ray.price (inner p hd r h) q i j u v ≤ ↑(speed i j u v)*δ := by
  refine priced _ q hd ?_ ?_ (tip_eq r p hd h) i j u v
  · have z : (∑ j, ∑ i, (rate i j : ℝ)) = 990 := by
      exact_mod_cast (by decide : (∑ j, ∑ i, rate i j) = 990)
    simp only [center,massCost,colCost,DPrice.inner,← Finset.sum_mul,z]
    ring
  · have z : (∑ j, (rate 0 j : ℝ)) = 102 := by
      exact_mod_cast (by decide : (∑ j, rate 0 j) = 102)
    simp only [top,rowCost,DPrice.inner,← Finset.sum_mul,z]
    ring

def scale (u v : Slot) :=
  2001/1000 * Ray.price (inner p hd r h) q (row (w.p.w.row u.1)) (w.p.w.col v.1)
    u.2 (labels (w.p.w.col v.1) v.2)

theorem scale_ok (u v : Slot) :
    scale r p hd h q u v ≤ ↑(charge (w:=w) u v)*δ :=
  bill r p hd h q _ _ _ _

theorem agree_ok (u v : Slot) :
    scale r p hd h q u v + 41/10*((radius (w:=w) r u v : ℝ)*δ) ≤
      (matchCost (w:=w) r u v : ℝ)/10*δ := by
  unfold matchCost
  push_cast
  linarith only [scale_ok r p hd h q u v]

theorem hit_ok (u v : Slot) :
    scale r p hd h q u v + 3*((radius (w:=w) r u v : ℝ)*δ) ≤
      (hitCost (w:=w) r u v : ℝ)/10*δ := by
  unfold hitCost
  push_cast
  linarith only [scale_ok r p hd h q u v]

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
end MIPStar.Connes.Phase3Gap.Osprey
