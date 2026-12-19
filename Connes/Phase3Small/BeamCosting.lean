import Connes.Phase3Small.BeamDeliver
import Connes.Phase3Small.BeamReady
import Connes.Phase3Small.DriftRead
import Connes.Phase3Weft.Strong

/-! Each unchanged question has a bound chosen by its number of labels.
For a moved question, charge each representative test together with the
two pin costs of that same moved row. All costs are in tenths. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Finset Weft
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
    (u : Layout n l t) (c : Board n m)

def extra (x : Fin l) (y : Fin (m+t)) :=
  if s.p.pass x y = s.p.x x then 0 else
  matchCost (w:=w) r (s.p.x x) (s.via x y) + matchCost (w:=w) r (s.p.pass x y) (s.via x y)

def cost (x : Fin l) (y : Fin (m+t)) :=
  extra (w:=w) r s x y + hitCost (w:=w) r (s.p.pass x y) (s.p.y y)

def Cheap (x : Fin l) (y : Fin (m+t)) : Prop :=
  cost (w:=w) r s x y ≤ 295000 ∨
    (cost (w:=w) r s x y ≤ 415000 ∧ ∀ a, (s.row x y a).val < 2)

instance (x : Fin l) (y : Fin (m+t)) : Decidable (Cheap (w:=w) r s x y) := by
  unfold Cheap; infer_instance

def pin (i : Fin t) (f : Face l) : ℕ :=
  matchCost (w:=w) r (s.p.x f.index) (s.p.y (Fin.natAdd m i))

def bothPins (i : Fin t) :=
  pin (w:=w) r s i (u.moved i).first + pin (w:=w) r s i (u.moved i).last

def hit (f : Face l) (y : Fin m) :=
  hitCost (w:=w) r (s.p.x f.index) (s.p.y (Fin.castAdd t y))

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  30 * hit (w:=w) r s f y ^ 2 + 8 * bothPins (w:=w) r s u i ^ 2 ≤ 6*590000^2

instance (i : Fin t) (f : Face l) (y : Fin m) : Decidable (Allow (w:=w) r s u i f y) := by
  unfold Allow; infer_instance

def Reliable (i : Fin t) (f : Face l) : Prop :=
  s.p.pass f.index (Fin.natAdd m i) = s.p.x f.index ∧
  (c.choices (u.origin f.index)).all (fun y => decide (Allow (w:=w) r s u i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Reliable (w:=w) r s u c i f) := by
  unfold Reliable; infer_instance

def Checked : Prop := (∀ x, (c.choices (u.origin x)).all (fun y =>
    decide (Cheap (w:=w) r s x (Fin.castAdd t y))) = true) ∧
  ∀ i, Reliable (w:=w) r s u c i (u.moved i).first ∧ Reliable (w:=w) r s u c i (u.moved i).last

instance : Decidable (Checked (w:=w) r s u c) := by unfold Checked; infer_instance

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

theorem quill : Checked (w:=Quill.mask) Quill.centers Quill.sheet
    QuillPayload.plan Braid.Frame.table := by decide +kernel
theorem lark : Checked (w:=Lark.mask) Lark.centers Lark.sheet
    LarkPayload.plan Braid.Frame.table := by decide +kernel
#print axioms quill
#print axioms lark
end MIPStar.Connes.Phase3Small.Beam
