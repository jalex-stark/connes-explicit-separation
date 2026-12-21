import Connes.Phase3Small.TidePins
import Deprecated.Connes.Phase3Small.TideBasics

/-! Declarations formerly in `Connes.Phase3Small.TidePins` that no main theorem uses. -/

/-! Separate transport costs for the representative edges used to transfer
a row and the two pins that read it. The latter enter the commutator linearly.
The commutator identity is the one in Phase3Gap/TightTurn. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Weft Matrix Finset
open Win (sign)
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers)
    (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

instance : Decidable (Ready (w:=w) r s u c) := by unfold Ready; infer_instance

theorem get {x : Fin l} (e : reliable (w:=w) r s u c x = true)
    {y : Fin (m+t)} (v : y ∈ (u.board c).choices x) : Direct (w:=w) r s x y :=
  of_decide_eq_true ((List.all_eq_true.mp e) y v)

noncomputable section
variable {r s u c} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Ready (w:=w) r s u c)

def left (x : Fin l) : Obs d := plain (D.a (s.p.x x))
def right (y : Fin (m+t)) : Obs k := plain (D.b (s.p.y y))

include h
theorem mirror (i : Fin t) (f : Face l) (e : f = (u.moved i).first ∨ f = (u.moved i).last)
    (a : I) (v : reliable (w:=w) r s u c f.index = true) :
    Square.Close ((pin (w:=w) r s i f : ℝ)/10*δ) (readBit (left D) f a*T)
      (T*part (right D (Fin.natAdd m i)) f.axis (sign a f.axis)) := by
  have z := u.used c f.index i (by rcases e with e|e <;> simp [Layout.uses,e])
  obtain ⟨l,k⟩ := direct h _ _ z (get _ _ _ _ v z).1
  unfold readBit left right
  rw [part_tag,part_tag]
  refine D.agrees _ _ l _ _ ?_ _
  intro x y p
  have q := k _ _ p
  rw [u.sent] at q
  have g : sign x f.axis = sign y f.axis := by
    rcases e with e|e <;> subst f <;> simp [MyRow.test,Face.test] at q <;> tauto
  simp [enc,g]

include ready in
theorem turn (i : Fin t) (a : I) :
    let z := u.moved i
    Square.Close (55000*δ) (readBit (left D) z.last a * readBit (left D) z.first a * T)
      (readBit (left D) z.first a * readBit (left D) z.last a * T) := by
  obtain ⟨v,z,g⟩ := ready i
  have p := mirror D h i _ (.inl rfl) a v
  have q := mirror D h i _ (.inr rfl) a z
  apply (change_order p q).mono
  have t' : (pin (w:=w) r s i (u.moved i).first : ℝ) + pin (w:=w) r s i (u.moved i).last ≤ 550000 :=
    by exact_mod_cast g
  linarith only [mul_le_mul_of_nonneg_right t' D.nonneg]

#print axioms turn
end
end MIPStar.Connes.Phase3Small.Tide
