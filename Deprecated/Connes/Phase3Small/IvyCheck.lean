import Deprecated.Connes.Phase3Small.IvyLink

namespace MIPStar.Connes.Phase3Small.Ivy
open Square Matrix Weft
open Harbor (Rates hit cost matchCost hitCost)
open Loft (Origin rawA rawB rawH Selected Used)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)

abbrev Seed (m t : ℕ) := Loft.Seed m t ⊕ Path m × Origin m t

def Proven (i : Fin t) (p : Path m) (z : Origin m t) : Prop :=
  let f := (u.moved i).first
  let g := (u.moved i).last
  let a := bill (w:=w) τ r s f.index p
  let b := 200*rawB (w:=w) τ r s u i z
  let h := 283*rawH (w:=w) τ r s u i z
  Cross (w:=w) s u c f.index f.axis p ∧
  Feather.Same (w:=w) s u c g.index (Fin.castAdd t z.last) g.axis z.lastAxis ∧
  Loft.Second (w:=w) s u c f.index (Fin.castAdd t z.last) f.axis g.axis z.lastAxis ∧
  (a+h)^2+(a+h+a+b)^2 ≤ z.price^2

instance (i : Fin t) (p : Path m) (z : Origin m t) :
    Decidable (Proven (w:=w) τ r s u c i p z) := by unfold Proven; dsimp only; infer_instance

def Valid (i : Fin t) (row : Seed m t) : Prop := match row with
  | .inl j => Loft.Valid (w:=w) τ r s u c i j
  | .inr pq => Proven (w:=w) τ r s u c i pq.1 pq.2

instance (i : Fin t) (z : Seed m t) : Decidable (Valid (w:=w) τ r s u c i z) := by
  cases z <;> unfold Valid <;> infer_instance

def credit (i : Fin t) (row : Seed m t) : Loft.Seed m t := match row with
  | .inl j => j
  | .inr pq => .inr {pq.2 with price := pq.2.price + bill (w:=w) τ r s (u.moved i).first.index pq.1}

variable (Z : Fin t → Seed m t) (L : ℕ)
def prices (i : Fin t) := credit (w:=w) τ r s u i (Z i)

def Ready : Prop :=
  (∀ x, Used u x → (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  ∀ i, Valid (w:=w) τ r s u c i (Z i) ∧
    Selected (w:=w) τ r s u c (prices (w:=w) τ r s u Z) L i (u.moved i).first ∧
    Selected (w:=w) τ r s u c (prices (w:=w) τ r s u Z) L i (u.moved i).last

instance : Decidable (Ready (w:=w) τ r s u c Z L) := by unfold Ready; infer_instance

end MIPStar.Connes.Phase3Small.Ivy
