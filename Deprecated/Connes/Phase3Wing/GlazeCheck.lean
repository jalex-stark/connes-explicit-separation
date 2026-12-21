import Deprecated.Connes.Phase3Wing.GlazeDesk
import Connes.Phase3Small.BeamOld

namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix Finset Weft Phase3Small
variable {n m l t : ℕ} (R : Ticket) (s : Relay l (m+t))
    (u : Layout n l t) (c : Board n m)

def extra (x : Fin l) (y : Fin (m+t)) :=
  if s.p.pass x y = s.p.x x then 0 else
  R.matchCost (s.p.x x) (s.via x y) + R.matchCost (s.p.pass x y) (s.via x y)

def single (x : Fin l) (y : Fin (m+t)) :=
  extra R s x y + R.hitCost (s.p.pass x y) (s.p.y y)

def pair (x : Fin l) (y : Fin (m+t)) :=
  extra R s x y + R.jointCost (s.p.pass x y) (s.p.y y)

def Focus (V : I → I → Bool) : Prop :=
  ∃ j : J, ∀ a b i : I, Win.sign a j = Win.sign b j → V a i = V b i

instance (V : I → I → Bool) : Decidable (Focus V) := by
  unfold Focus; infer_instance

def Cheap (x : Fin l) (y : Fin (m+t)) (V : I → I → Bool) : Prop :=
  single R s x y ≤ 255000 ∨ (pair R s x y ≤ 510000 ∧ (∀ a, (s.row x y a).val < 2)) ∨
  (s.p.pass x y = s.p.x x ∧ R.jointCost (s.p.x x) (s.p.y y) ≤ 510000 ∧ Focus V)

instance (x : Fin l) (y : Fin (m+t)) (V : I → I → Bool) : Decidable (Cheap R s x y V) := by
  unfold Cheap; infer_instance

def pin (i : Fin t) (f : Face l) : ℕ :=
  R.matchCost (s.p.x f.index) (s.p.y (Fin.natAdd m i))

def bothPins (i : Fin t) := pin R s i (u.moved i).first + pin R s i (u.moved i).last

def hit (f : Face l) (y : Fin m) := R.jointCost (s.p.x f.index) (s.p.y (Fin.castAdd t y))

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  15 * hit R s f y ^ 2 + 8 * bothPins R s u i ^ 2 ≤ 6*510000^2

instance (i : Fin t) (f : Face l) (y : Fin m) : Decidable (Allow R s u i f y) := by
  unfold Allow; infer_instance

def Selected (i : Fin t) (f : Face l) : Prop :=
  s.p.pass f.index (Fin.natAdd m i) = s.p.x f.index ∧
  (c.choices (u.origin f.index)).all (fun y => decide (c.color y = f.axis → Allow R s u i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected R s u c i f) := by
  unfold Selected; infer_instance

def Checked : Prop := (∀ x, (c.choices (u.origin x)).all (fun y =>
    decide (Cheap R s x (Fin.castAdd t y) (c.check (u.origin x) y))) = true) ∧
  ∀ i, Selected R s u c i (u.moved i).first ∧ Selected R s u c i (u.moved i).last

instance : Decidable (Checked R s u c) := by unfold Checked; infer_instance

end MIPStar.Connes.Phase3Wing.Glaze
