import Connes.Phase3Small.FeatherPins

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Weft
open Beam (Rates hit cost)
variable {d k n m l t : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J) (L : ℕ)

def LayoutOK : Prop := ∀ x,
  (c.choices (u.origin x)).all (fun y =>
    decide (s.covers w (u.board c) x (Fin.castAdd t y))) = true

instance : Decidable (LayoutOK (w:=w) s u c) := by unfold LayoutOK; infer_instance

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  30 * hit (w:=w) r s f y ^ 2 + 8 * charge (w:=w) r s u z i ^ 2 ≤ 6*(10*L)^2

instance (i : Fin t) (f : Face l) (y : Fin m) :
    Decidable (Allow (w:=w) r s u z L i f y) := by unfold Allow; infer_instance

def Selected (i : Fin t) (f : Face l) : Prop :=
  (c.choices (u.origin f.index)).all (fun y =>
    decide (c.color y = f.axis → Allow (w:=w) r s u z L i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) r s u c z L i f) := by
  unfold Selected
  infer_instance

def Ready : Prop :=
  (∀ x, (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  ∀ i, Valid (w:=w) s u c z i ∧
    Selected (w:=w) r s u c z L i (u.moved i).first ∧
    Selected (w:=w) r s u c z L i (u.moved i).last

instance : Decidable (Ready (w:=w) r s u c z L) := by unfold Ready; infer_instance

variable {r s u c z L}
theorem direct (h : LayoutOK (w:=w) s u c) (x : Fin l) (y : Fin m)
    (e : y ∈ c.choices (u.origin x))
    (a : s.p.pass x (Fin.castAdd t y) = s.p.x x) :
    w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
    ∀ i j, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) i j = true →
      (u.board c).check x (Fin.castAdd t y) i j = true := by
  obtain ⟨p,_,k⟩ := of_decide_eq_true (List.all_eq_true.mp (h x) y e)
  rw [a] at p k
  exact ⟨p,fun i j t => k _ _ _ rfl t⟩

#print axioms direct
end MIPStar.Connes.Phase3Small.Feather
