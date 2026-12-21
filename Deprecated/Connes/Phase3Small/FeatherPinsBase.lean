import Connes.Phase3Small.BeamOld
import Connes.ClipTurn

/-! The new pin check reads the full first bit and the second on the
positive branch. A full copy of that second bit is already a consequence
of an original comparison. -/
namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Weft
open Win (sign)
open Mux (Meter)
open Beam (Rates matchCost hitCost)
open Beam.Read (alice bob)
open Tide (plain part_tag part_sign)
open Phase3Weft (comm)

variable {d k n m l t : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J)

def Same (x : Fin l) (y : Fin (m+t)) (i j : J) : Prop :=
  w.usable (s.p.x x) (s.p.y y) ∧
  ∀ a b, s.board (u.board c) (s.p.x x) (s.p.y y) a b = true → sign a i = sign b j

instance (x : Fin l) (y : Fin (m+t)) (i j : J) :
    Decidable (Same (w:=w) s u c x y i j) := by unfold Same; infer_instance

def Branch (x : Fin l) (y : Fin (m+t)) (i j : J) : Prop :=
  w.usable (s.p.x x) (s.p.y y) ∧
  ∀ a b, s.board (u.board c) (s.p.x x) (s.p.y y) a b = true →
     sign b i = true → sign a j = sign b j

instance (x : Fin l) (y : Fin (m+t)) (i j : J) :
    Decidable (Branch (w:=w) s u c x y i j) := by unfold Branch; infer_instance

def Valid (i : Fin t) : Prop :=
  let f := (u.moved i).first
  let g := (u.moved i).last
  Same (w:=w) s u c f.index (Fin.natAdd m i) f.axis f.axis ∧
    Same (w:=w) s u c g.index (Fin.castAdd t (z i).1) g.axis (z i).2 ∧
    Branch (w:=w) s u c g.index (Fin.natAdd m i) f.axis g.axis

instance (i : Fin t) : Decidable (Valid (w:=w) s u c z i) := by
  unfold Valid
  dsimp only
  infer_instance

def charge (i : Fin t) : ℕ :=
  8 * Beam.pin (w:=w) r s i (u.moved i).first +
  2 * matchCost (w:=w) r (s.p.x (u.moved i).last.index) (s.p.y (Fin.castAdd t (z i).1)) +
  4 * hitCost (w:=w) r (s.p.x (u.moved i).last.index) (s.p.y (Fin.natAdd m i))

noncomputable section
variable {r s u c z} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) r (s.board (u.board c)) T δ)

end
end MIPStar.Connes.Phase3Small.Feather
