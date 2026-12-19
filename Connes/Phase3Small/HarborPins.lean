import Connes.Phase3Small.Harbor

/-! The new pin check reads the full first bit and the second on the
positive branch. A full copy of that second bit is already a consequence
of an original comparison. -/
namespace MIPStar.Connes.Phase3Small.Harbor
open Square Matrix Weft
open Win (sign)
open Mux (Meter)
open Feather (Same Branch Valid)
open Tide (slim slim_proj)
open Tide (plain part_tag part_sign)
open Phase3Weft (comm)

variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J)

noncomputable section
variable {r s u c z} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem same (x : Fin l) (y : Fin (m+t)) (i j : J) (e : Same (w:=w) s u c x y i j) :
    Square.Close ((matchCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ)
      (part (alice D x) i true*T) (T*part (bob D y) j true) := by
  unfold alice bob
  rw [part_tag,part_tag]
  refine D.agrees _ _ e.1 _ _ ?_ _
  intro a b h
  simp [Tide.enc,e.2 _ _ h]

theorem branch (x : Fin l) (y : Fin (m+t)) (i j : J)
    (e : Branch (w:=w) s u c x y i j) :
    Square.Close (283/200*((hitCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ))
      (part (alice D x) j true*(T*part (bob D y) i true))
      (T*part (bob D y) i true * part (bob D y) j true) := by
  have block (a b : Bool) (n : a ≠ b) :
      size (part (alice D x) j a*(T*part (bob D y) i true) * part (bob D y) j b) ≤
        (hitCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ := by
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
  have h := D.nonneg
  rw [← slim_proj (alice D x),← slim_proj (bob D y) j]
  have h' : 0 ≤ (hitCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ := by positivity
  apply Phase3Gap.paired _ _ _ _ h'
  · simp only [slim_proj,Bool.not_true]
    exact p
  · simp only [slim_proj,Bool.not_true]
    exact q

theorem comm_price (i : Fin t) (e : Feather.Valid (w:=w) s u c z i) :
    let f := (u.moved i).first
    let g := (u.moved i).last
    size (comm (alice D f.index) (alice D g.index) f.axis g.axis T)^2 ≤
      (charge (w:=w) τ r s u z i : ℝ)/2000^2*δ^2 := by
  have a := same D _ _ _ _ e.1
  have b := same D _ _ _ _ e.2.1
  have h := branch D _ _ _ _ e.2.2
  rw [← slim_proj] at a b
  rw [← slim_proj] at h
  rw [← slim_proj (bob D (Fin.natAdd m i)) (u.moved i).last.axis] at h
  have j := Sweep.turn _ _ _ (part_proj _ _ _) (part_proj _ _ _) a b h
  simp only [slim_proj] at j
  apply j.trans
  unfold charge pin
  push_cast
  exact le_of_eq (by ring)

#print axioms same
#print axioms branch
#print axioms comm_price
end
end MIPStar.Connes.Phase3Small.Harbor
