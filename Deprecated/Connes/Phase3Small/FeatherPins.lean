import Connes.Phase3Small.FeatherPins
import Deprecated.Connes.Phase3Small.Feather

/-! Declarations formerly in `Connes.Phase3Small.FeatherPins` that no main theorem uses. -/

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

noncomputable section
variable {r s u c z} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) r (s.board (u.board c)) T δ)

theorem same (x : Fin l) (y : Fin (m+t)) (i j : J) (e : Same (w:=w) s u c x y i j) :
    Square.Close ((matchCost (w:=w) r (s.p.x x) (s.p.y y) : ℝ)/10*δ)
      (part (alice D x) i true*T) (T*part (bob D y) j true) := by
  unfold alice bob
  rw [part_tag,part_tag]
  refine D.agrees _ _ e.1 _ _ ?_ _
  intro a b h
  simp [Tide.enc,e.2 _ _ h]

theorem branch (x : Fin l) (y : Fin (m+t)) (i j : J)
    (e : Branch (w:=w) s u c x y i j) :
    Square.Close (2*((hitCost (w:=w) r (s.p.x x) (s.p.y y) : ℝ)/10*δ))
      (part (alice D x) j true*(T*part (bob D y) i true))
      (T*part (bob D y) i true * part (bob D y) j true) := by
  have block (a b : Bool) (n : a ≠ b) :
      size (part (alice D x) j a*(T*part (bob D y) i true) * part (bob D y) j b) ≤
        (hitCost (w:=w) r (s.p.x x) (s.p.y y) : ℝ)/10*δ := by
    unfold alice bob
    rw [part_sign,part_sign,part_sign,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((Meter.post _ _).P b),Nine.both]
    apply D.hit _ _ e.1
    intro p q hp hq
    rw [Prod.mk.injEq] at hq
    apply Bool.eq_false_iff.mpr
    intro h
    exact n (hp.symm.trans ((e.2 p q h hq.1).trans hq.2))
  have p := block true false (by decide)
  have q := block false true (by decide)
  rw [Phase3Weft.complement] at p q
  exact Nine.two_blocks p q

theorem comm_price (i : Fin t) (e : Valid (w:=w) s u c z i) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (comm (alice D f.index) (alice D g.index) f.axis g.axis T) ≤
      (charge (w:=w) r s u z i : ℝ)/10*δ := by
  have a := same D _ _ _ _ e.1
  have b := same D _ _ _ _ e.2.1
  have h := branch D _ _ _ _ e.2.2
  apply (turn (part_proj _ _ _) (part_proj _ _ _) (part_proj _ _ _) (part_proj _ _ _)
    (part_proj _ _ _) a b h).trans
  unfold charge Beam.pin
  push_cast
  exact le_of_eq (by ring)

#print axioms same
#print axioms branch
#print axioms comm_price
end
end MIPStar.Connes.Phase3Small.Feather
