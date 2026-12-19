import Connes.Phase3Small.IvyRound

/-! Two old columns use complementary values of the same control sign.
A shared third column ties their two copies of that control. -/
namespace MIPStar.Connes.Phase3Small.Ivy
open Square Matrix Weft
open Double (Slot)
open Mux (Meter)
open Win (sign)
open Tide (plain slim slim_proj part_tag part_sign)
open Harbor (Rates alice bob matchCost hitCost)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
   (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

def Link (x y : Slot) (i : J) : Prop := w.usable x y ∧
   ∀ a b, s.board (u.board c) x y a b = true → sign a i = sign b 0

instance (x y : Slot) (i : J) : Decidable (Link (w:=w) s u c x y i) := by unfold Link; infer_instance

def Cut (x : Fin l) (y : Fin m) (i : J) (p : Bool) : Prop :=
  w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
  ∀ a b, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) a b = true →
    sign b 0 = p → sign a i = sign b 1

instance (x : Fin l) (y : Fin m) (i : J) (p : Bool) : Decidable (Cut (w:=w) s u c x y i p) := by
  unfold Cut; infer_instance

structure Path (m : ℕ) where
  high : Fin m
  low : Fin m
  start : Slot
  finish : Slot
  via : Slot
  axis : J

def Cross (x : Fin l) (i : J) (z : Path m) : Prop :=
  Cut (w:=w) s u c x z.high i true ∧ Cut (w:=w) s u c x z.low i false ∧
  Link (w:=w) s u c z.start (s.p.y (Fin.castAdd t z.high)) z.axis ∧
  Link (w:=w) s u c z.start z.via z.axis ∧
  Link (w:=w) s u c z.finish z.via z.axis ∧
  Link (w:=w) s u c z.finish (s.p.y (Fin.castAdd t z.low)) z.axis

instance (x : Fin l) (i : J) (z : Path m) : Decidable (Cross (w:=w) s u c x i z) := by
  unfold Cross; infer_instance

def travel (z : Path m) : ℕ :=
  matchCost (w:=w) τ r z.start (s.p.y (Fin.castAdd t z.high)) +
  matchCost (w:=w) τ r z.start z.via +
  matchCost (w:=w) τ r z.finish z.via +
  matchCost (w:=w) τ r z.finish (s.p.y (Fin.castAdd t z.low))

def branch (x : Fin l) (y : Fin m) :=
  hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y))

def bill (x : Fin l) (z : Path m) :=
  2*(200*travel (w:=w) τ r s z + 283*(branch (w:=w) τ r s x z.high + branch (w:=w) τ r s x z.low))

noncomputable section
variable {s u c r τ} {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem link (x y : Slot) (i : J) (e : Link (w:=w) s u c x y i) :
    Square.Close ((matchCost (w:=w) τ r x y : ℝ)/10*δ)
      (part (plain (D.a x)) i true*T) (T*part (plain (D.b y)) 0 true) := by
  rw [part_tag,part_tag]
  refine D.agrees _ _ e.1 _ _ ?_ _
  intro a b h
  simp [Tide.enc,e.2 _ _ h]

theorem across (x : Fin l) (i : J) (z : Path m) (e : Cross (w:=w) s u c x i z) :
    Square.Close ((travel (w:=w) τ r s z : ℝ)/10*δ)
      (T*part (bob D (Fin.castAdd t z.high)) 0 true)
      (T*(1-part (bob D (Fin.castAdd t z.low)) 0 false)) := by
  obtain ⟨_,_,a,b,d,h⟩ := e
  rw [Phase3Weft.complement,sub_sub_cancel]
  have n := (((link D _ _ _ a).symm.trans (link D _ _ _ b)).trans (link D _ _ _ d).symm).trans
      (link D _ _ _ h)
  exact n.mono (by unfold travel; push_cast; ring_nf; exact le_rfl)

theorem cut (x : Fin l) (y : Fin m) (i : J) (p : Bool) (e : Cut (w:=w) s u c x y i p) :
    let Y := bob D (Fin.castAdd t y)
    Square.Close (283/200*((branch (w:=w) τ r s x y : ℝ)/10*δ))
      ((slim (alice D x) i).P true*(T*part Y 0 p)) (T*part Y 0 p*part Y 1 true) := by
  have h := D.nonneg
  dsimp only
  rw [← slim_proj (bob D _) 1]
  refine Phase3Gap.paired _ _ _ _ (by positivity) ?_ ?_
  all_goals
    simp only [slim_proj,Bool.not_true]
    unfold alice bob
    rw [part_sign,part_sign,part_sign,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((Meter.post _ _).P _),Nine.both]
    apply D.hit _ _ e.1
    intro a b ha hb
    rw [Prod.mk.injEq] at hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have q := e.2 a b t' hb.1
    simp [ha,hb.2] at q

theorem full (x : Fin l) (i : J) (z : Path m) (e : Cross (w:=w) s u c x i z) :
    ∃ q : Meter Bool k, Square.Close ((bill (w:=w) τ r s x z : ℝ)/2000*δ)
      ((slim (alice D x) i).P true*T) (T*q.P true) := by
  have commute (y : Fin m) (p : Bool) :
      let Q := bob D (Fin.castAdd t y)
      IsHermitian (part Q 0 p*part Q 1 true) := by
    dsimp only
    rw [IsHermitian,conjTranspose_mul,(part_proj _ _ _).isSelfAdjoint.isHermitian.eq,
      (part_proj _ _ _).isSelfAdjoint.isHermitian.eq,part_comm]
  obtain ⟨q,h⟩ := joined _ (commute z.high true) (commute z.low false)
      (across D x i z e) (cut D _ _ _ _ e.1) (cut D _ _ _ _ e.2.1)
  exact ⟨q,h.mono (by unfold bill; push_cast; exact le_of_eq (by ring))⟩

#print axioms across
#print axioms cut
#print axioms full
end
end MIPStar.Connes.Phase3Small.Ivy
