import Deprecated.Connes.Phase3Small.SweepPrice
import Deprecated.Connes.Phase3Small.TiltBoundBase
import Deprecated.Connes.Phase3Small.FeatherReadBase

/-! The same positive-branch estimates apply with either ordinary
or tilted lift prices. All slot prices are in tenths. -/
namespace MIPStar.Connes.Phase3Small.Harbor
open Square Matrix Finset Weft
open Mux (Meter)
open Double (Slot Test)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J)

def matchCost (x y : Slot) : ℕ :=
  if τ then Beam.Tilted.matchCost (w:=w) r x y else Beam.matchCost (w:=w) r x y

def hitCost (x y : Slot) : ℕ :=
  if τ then Beam.Tilted.hitCost (w:=w) r x y else Beam.hitCost (w:=w) r x y

structure Rates (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  nonneg : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), w.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ (hitCost (w:=w) τ r u v : ℝ)/10*δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close ((matchCost (w:=w) τ r u v : ℝ)/10*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

def extra (x : Fin l) (y : Fin (m+t)) :=
  if s.p.pass x y = s.p.x x then 0 else
  matchCost (w:=w) τ r (s.p.x x) (s.via x y) + matchCost (w:=w) τ r (s.p.pass x y) (s.via x y)

def cost (x : Fin l) (y : Fin (m+t)) :=
  extra (w:=w) τ r s x y + hitCost (w:=w) τ r (s.p.pass x y) (s.p.y y)

def pin (i : Fin t) (f : Face l) : ℕ :=
  matchCost (w:=w) τ r (s.p.x f.index) (s.p.y (Fin.natAdd m i))

def hit (f : Face l) (y : Fin m) :=
  hitCost (w:=w) τ r (s.p.x f.index) (s.p.y (Fin.castAdd t y))

def charge (i : Fin t) : ℕ :=
  let f := (u.moved i).first
  let g := (u.moved i).last
  let a := 200 * pin (w:=w) τ r s i f
  let b := 200 * matchCost (w:=w) τ r (s.p.x g.index) (s.p.y (Fin.castAdd t (z i).1))
  let h := 283 * hitCost (w:=w) τ r (s.p.x g.index) (s.p.y (Fin.natAdd m i))
  (a+h)^2+(a+h+a+b)^2

variable {T : Rect d k} {δ : ℝ} {τ r}
noncomputable section
def steady {c : Test} (D : Beam.Rates (w:=w) r c T δ) : Rates (w:=w) false r c T δ :=
  ⟨D.a,D.b,D.nonneg,D.hit,D.agrees⟩

def tilt {c : Test} (D : Beam.Tilted.Rates (w:=w) r c T δ) : Rates (w:=w) true r c T δ :=
  ⟨D.a,D.b,D.nonneg,D.hit,D.agrees⟩

variable {s u c} (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

def alice (x : Fin l) : Obs d := Tide.plain (D.a (s.p.x x))
def bob (y : Fin (m+t)) : Obs k := Tide.plain (D.b (s.p.y y))

end
end MIPStar.Connes.Phase3Small.Harbor
