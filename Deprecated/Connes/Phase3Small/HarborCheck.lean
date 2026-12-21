import Deprecated.Connes.Phase3Small.HarborPins

namespace MIPStar.Connes.Phase3Small.Harbor
open Square Matrix Weft
open Feather (Valid)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J) (L : ℕ)

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  30 * 200^2 * hit (w:=w) τ r s f y ^ 2 + 8 * charge (w:=w) τ r s u z i ≤ 6*(2000*L)^2

instance (i : Fin t) (f : Face l) (y : Fin m) :
    Decidable (Allow (w:=w) τ r s u z L i f y) := by unfold Allow; infer_instance

def Selected (i : Fin t) (f : Face l) : Prop :=
  (c.choices (u.origin f.index)).all (fun y =>
    decide (c.color y = f.axis → Allow (w:=w) τ r s u z L i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) τ r s u c z L i f) := by
  unfold Selected
  infer_instance

def Ready : Prop :=
  (∀ x, (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  ∀ i, Feather.Valid (w:=w) s u c z i ∧
    Selected (w:=w) τ r s u c z L i (u.moved i).first ∧
    Selected (w:=w) τ r s u c z L i (u.moved i).last

instance : Decidable (Ready (w:=w) τ r s u c z L) := by unfold Ready; infer_instance

end MIPStar.Connes.Phase3Small.Harbor
