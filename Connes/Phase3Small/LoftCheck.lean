import Connes.Phase3Small.LoftPins

namespace MIPStar.Connes.Phase3Small.Loft
open Square Matrix Weft
open Harbor (Rates hit cost matchCost hitCost)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (Z : Fin t → Seed m t) (L : ℕ)

def rawA (i : Fin t) (z : Origin m t) : ℕ :=
  matchCost (w:=w) τ r (s.p.x (u.moved i).first.index) (s.p.y z.first)

def rawB (i : Fin t) (z : Origin m t) : ℕ :=
  matchCost (w:=w) τ r (s.p.x (u.moved i).last.index) (s.p.y (Fin.castAdd t z.last))

def rawH (i : Fin t) (z : Origin m t) : ℕ :=
  hitCost (w:=w) τ r (s.p.x (u.moved i).first.index) (s.p.y (Fin.castAdd t z.last))

def Proven (i : Fin t) (z : Origin m t) : Prop :=
  let f := (u.moved i).first
  let g := (u.moved i).last
  let a := 200 * rawA (w:=w) τ r s u i z
  let b := 200 * rawB (w:=w) τ r s u i z
  let h := 283 * rawH (w:=w) τ r s u i z
  First (w:=w) s u c f.index z.first f.axis z.firstAxis z.value ∧
  Feather.Same (w:=w) s u c g.index (Fin.castAdd t z.last) g.axis z.lastAxis ∧
  Second (w:=w) s u c f.index (Fin.castAdd t z.last) f.axis g.axis z.lastAxis ∧
  (a+h)^2+(a+h+a+b)^2 ≤ z.price^2

instance (i : Fin t) (z : Origin m t) : Decidable (Proven (w:=w) τ r s u c i z) := by
  unfold Proven
  dsimp only
  infer_instance

def Valid (i : Fin t) (row : Seed m t) : Prop := match row with
  | .inl j => Feather.Valid (w:=w) s u c (fun _ => j) i
  | .inr z => Proven (w:=w) τ r s u c i z

instance (i : Fin t) (z : Seed m t) : Decidable (Valid (w:=w) τ r s u c i z) := by
  cases z <;> unfold Valid <;> infer_instance

def charge (i : Fin t) (row : Seed m t) : ℕ := match row with
  | .inl j => Harbor.charge (w:=w) τ r s u (fun _ => j) i
  | .inr z => (200*rawA (w:=w) τ r s u i z + 200*rawB (w:=w) τ r s u i z + z.price)^2

def Used (x : Fin l) : Prop := u.restore (u.origin x) = .inl x

instance (x : Fin l) : Decidable (Used u x) := by unfold Used; infer_instance

def LayoutOK : Prop := ∀ x, Used u x →
  (c.choices (u.origin x)).all (fun y =>
    decide (s.covers w (u.board c) x (Fin.castAdd t y))) = true

instance : Decidable (LayoutOK (w:=w) s u c) := by unfold LayoutOK; infer_instance

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  s.covers w (u.board c) f.index (Fin.castAdd t y) ∧
  30 * 200^2 * hit (w:=w) τ r s f y ^ 2 + 8 * charge (w:=w) τ r s u i (Z i) ≤ 6*(2000*L)^2

instance (i : Fin t) (f : Face l) (y : Fin m) :
    Decidable (Allow (w:=w) τ r s u c Z L i f y) := by unfold Allow; infer_instance

def Selected (i : Fin t) (f : Face l) : Prop :=
  (c.choices (u.origin f.index)).all (fun y =>
    decide (c.color y = f.axis → Allow (w:=w) τ r s u c Z L i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) τ r s u c Z L i f) := by
  unfold Selected
  infer_instance

def Ready : Prop :=
  (∀ x, Used u x → (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  ∀ i, Valid (w:=w) τ r s u c i (Z i) ∧
    Selected (w:=w) τ r s u c Z L i (u.moved i).first ∧
    Selected (w:=w) τ r s u c Z L i (u.moved i).last

instance : Decidable (Ready (w:=w) τ r s u c Z L) := by unfold Ready; infer_instance

variable {τ r s u c Z L}
theorem direct (x : Fin l) (y : Fin m)
    (e : s.covers w (u.board c) x (Fin.castAdd t y))
    (a : s.p.pass x (Fin.castAdd t y) = s.p.x x) :
    w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
    ∀ i j, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) i j = true →
      (u.board c).check x (Fin.castAdd t y) i j = true := by
  obtain ⟨p,_,k⟩ := e
  rw [a] at p k
  exact ⟨p,fun i j t => k _ _ _ rfl t⟩

#print axioms direct
end MIPStar.Connes.Phase3Small.Loft
