import Connes.Phase3Small.IvyLink

/-! Priced travel between two complementary cuts. The two left
control outputs may coincide, and either comparison may be negated. -/
namespace MIPStar.Connes.Phase3Small.Fern
open Square Matrix Weft
open Double (Slot)
open Mux (Meter)
open Win (sign)
open Tide (plain slim slim_proj part_tag part_sign)
open Harbor (Rates alice bob matchCost hitCost)
open Ivy (Cut branch)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
   (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

def Link (x y : Slot) (i : J) (a b : Bool) : Prop := w.usable x y ∧
   ∀ q z, s.board (u.board c) x y q z = true →
     decide (sign q i = a) = decide (sign z 0 = b)

instance (x y : Slot) (i : J) (a b : Bool) : Decidable (Link (w:=w) s u c x y i a b) := by
  unfold Link; infer_instance

structure Path (m : ℕ) where
  high : Fin m
  low : Fin m
  start : Slot
  finish : Slot
  via : Slot
  axis : J
  onStart : Bool
  onFinish : Bool
  onVia : Bool
  onLow : Bool

def Cross (x : Fin l) (i : J) (z : Path m) : Prop :=
  Cut (w:=w) s u c x z.high i true ∧ Cut (w:=w) s u c x z.low i z.onLow ∧
  Link (w:=w) s u c z.start (s.p.y (Fin.castAdd t z.high)) z.axis z.onStart true ∧
  Link (w:=w) s u c z.finish (s.p.y (Fin.castAdd t z.low)) z.axis z.onFinish (!z.onLow) ∧
  Link (w:=w) s u c z.start z.via z.axis z.onStart z.onVia ∧
  Link (w:=w) s u c z.finish z.via z.axis z.onFinish z.onVia

instance (x : Fin l) (i : J) (z : Path m) : Decidable (Cross (w:=w) s u c x i z) := by
  unfold Cross; infer_instance

def bridge (z : Path m) : ℕ :=
  if z.start=z.finish ∧ z.onStart=z.onFinish then 0 else
    matchCost (w:=w) τ r z.start z.via + matchCost (w:=w) τ r z.finish z.via

def travel (z : Path m) : ℕ :=
  matchCost (w:=w) τ r z.start (s.p.y (Fin.castAdd t z.high)) +
  bridge (w:=w) τ r z +
  matchCost (w:=w) τ r z.finish (s.p.y (Fin.castAdd t z.low))

def bill (x : Fin l) (z : Path m) :=
  200*travel (w:=w) τ r s z + 283*(branch (w:=w) τ r s x z.high + branch (w:=w) τ r s x z.low)

noncomputable section
variable {s u c r τ} {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem tag (P : Meter I d) (i : J) (b : Bool) :
    part (plain P) i b = (P.post (fun a => Tide.tag (decide (sign a i = b)))).P (Tide.tag true) := by
  rw [part_tag]
  change P.bunch (Tide.enc i) (Tide.tag b) =
    P.bunch (fun a => Tide.tag (decide (sign a i = b))) (Tide.tag true)
  apply Finset.sum_congr rfl
  intro j _
  unfold Tide.tag Tide.enc
  cases b <;> cases e : sign j i <;> simp [e]

theorem link (x y : Slot) (i : J) (a b : Bool) (e : Link (w:=w) s u c x y i a b) :
    Square.Close ((matchCost (w:=w) τ r x y : ℝ)/10*δ)
      (part (plain (D.a x)) i a*T) (T*part (plain (D.b y)) 0 b) := by
  rw [tag,tag]
  refine D.agrees _ _ e.1 _ _ ?_ _
  intro q z h
  exact congrArg Tide.tag (e.2 q z h)

theorem across (x : Fin l) (i : J) (z : Path m) (e : Cross (w:=w) s u c x i z) :
    Square.Close ((travel (w:=w) τ r s z : ℝ)/10*δ)
      (T*part (bob D (Fin.castAdd t z.high)) 0 true +
       T*part (bob D (Fin.castAdd t z.low)) 0 z.onLow) T := by
  obtain ⟨_,_,a,b,d,h⟩ := e
  have mid : Square.Close ((bridge (w:=w) τ r z : ℝ)/10*δ)
      (part (plain (D.a z.start)) z.axis z.onStart*T)
      (part (plain (D.a z.finish)) z.axis z.onFinish*T) := by
    unfold bridge
    split
    · next e =>
        simp only [e.1,e.2,Nat.cast_zero,zero_div,zero_mul]
        exact Square.Close.refl _
    · exact ((link D _ _ _ _ _ d).trans (link D _ _ _ _ _ h).symm).mono
        (by push_cast; ring_nf; exact le_rfl)
  have n := ((link D _ _ _ _ _ a).symm.trans mid).trans (link D _ _ _ _ _ b)
  have eq : part (bob D (Fin.castAdd t z.low)) 0 (!z.onLow) =
      1 - part (bob D (Fin.castAdd t z.low)) 0 z.onLow := by
    cases z.onLow <;> simp only [Bool.not_true,Bool.not_false,Phase3Weft.complement,sub_sub_cancel]
  change Square.Close _ _ (T*part (bob D (Fin.castAdd t z.low)) 0 (!z.onLow)) at n
  rw [eq,Matrix.mul_sub,Matrix.mul_one] at n
  have y := n.add (Square.Close.refl (T*part (bob D (Fin.castAdd t z.low)) 0 z.onLow))
  rw [add_zero,sub_add_cancel] at y
  exact y.mono (by unfold travel; push_cast; ring_nf; exact le_rfl)

#print axioms across
end
end MIPStar.Connes.Phase3Small.Fern
