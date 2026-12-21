import Deprecated.Connes.Phase3Small.CanopyBase

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Weft
open Fern (Seed)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)
  (d : Design l m t) (Z : Fin t → Seed m t) (L : ℕ)

def rows := decide (∀ i, Row (w:=w) τ r s u c d Z i)
def jobs := decide (∀ i, Bud.Tested (w:=w) τ r s u c (d.job i))
def inverted := decide (∀ y, d.inverted y = true → (d.invert y).column = y ∧ Bloom.Tested (w:=w) τ r s u c (d.invert y))
def grid := decide (∀ x, Edges (w:=w) τ r s u c d Z L x)

variable {τ r s u c d Z L}
theorem verify (h : 580000 ≤ L) (a : ∀ q, Loft.Used u q → d.spare q = none)
    (b : rows (w:=w) τ r s u c d Z = true)
    (f : jobs (w:=w) τ r s u c d = true)
    (i : inverted (w:=w) τ r s u c d = true)
    (g : grid (w:=w) τ r s u c d Z L = true) :
    Ready (w:=w) τ r s u c d Z L :=
  ⟨h,a,of_decide_eq_true b,of_decide_eq_true f,of_decide_eq_true i,of_decide_eq_true g⟩
end MIPStar.Connes.Phase3Small.Canopy
