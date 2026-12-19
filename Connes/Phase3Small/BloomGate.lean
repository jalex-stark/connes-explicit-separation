import Connes.Phase3Small.Bloom
import Connes.Phase3Small.Mast
import Connes.Phase3Small.BudCheck

namespace MIPStar.Connes.Phase3Small.Bloom
open Square Matrix Weft
open Win (sign)
open Double (Slot)
open Harbor (Rates alice bob hitCost matchCost)
open Tide (plain slim slim_proj part_sign)
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

structure Job (l m t : ℕ) where
  column : Fin m
  replacement : Fin (m+t)
  witness : Fin l
  axis : J
  surrogate : Slot
  control : Fin l
  root : J
  side : Bool

def Cut (x y : Slot) (i : J) (val : Bool) : Prop :=
  w.usable x y ∧
  ∀ a b, s.board (u.board c) x y a b = true → sign b 1 = true → decide (sign a i = val) = sign b 0

instance (x y : Slot) (i : J) (val : Bool) :
    Decidable (Cut (w:=w) s u c x y i val) := by unfold Cut; infer_instance

variable (j : Job l m t)

def Tested : Prop :=
  let y := Fin.castAdd t j.column
  Feather.Same (w:=w) s u c j.control y j.root 1 ∧
  Fern.Link (w:=w) s u c (s.p.x j.witness) (s.p.y j.replacement) j.axis j.side true ∧
  Fern.Link (w:=w) s u c j.surrogate (s.p.y j.replacement) j.axis j.side true ∧
  Cut (w:=w) s u c j.surrogate (s.p.y y) j.axis j.side ∧
  matchCost (w:=w) τ r (s.p.x j.control) (s.p.y y) ≤ 320000 ∧
  matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) ≤ 150000 ∧
  matchCost (w:=w) τ r j.surrogate (s.p.y j.replacement) ≤ 190000 ∧
  283*hitCost (w:=w) τ r j.surrogate (s.p.y y) ≤ 26000*2000

instance : Decidable (Tested (w:=w) τ r s u c j) := by
  unfold Tested; dsimp only; infer_instance

noncomputable section
variable {τ r s u c j} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

def signed (P : Obs d) (i : J) (a : Bool) := Mast.asObs (Loft.select P i a) i

theorem chosen (P : Obs d) (i : J) (a : Bool) :
    part (signed P i a) i true = part P i a := by
  rw [signed,Mast.part_code,Loft.selected]

theorem event (P : Obs d) (i : J) (a v : Bool) :
    part (signed P i a) i v = part P i (decide (v=a)) := by
  cases v
  · rw [Phase3Weft.complement,chosen]
    cases a <;> simp [Phase3Weft.complement]
  · rw [chosen]
    cases a <;> rfl

theorem cut (x y : Slot) (i : J) (val : Bool) (e : Cut (w:=w) s u c x y i val) :
    let Y := plain (D.b y)
    Square.Close (283/200*((hitCost (w:=w) τ r x y : ℝ)/10*δ))
      (part (plain (D.a x)) i val*(T*part Y 1 true)) (T*part Y 1 true*part Y 0 true) := by
  have h := D.nonneg
  dsimp only
  rw [← Loft.selected (plain (D.a x)) i val,← slim_proj (plain (D.b y)) 0]
  refine Phase3Gap.paired _ _ _ _ (by positivity) ?_ ?_
  all_goals
    simp only [slim_proj,Bool.not_true]
    change size (((D.a x).post (fun a => decide (sign a i = val))).P _ *
      (T * part (plain (D.b y)) 1 true) * part (plain (D.b y)) 0 _) ≤ _
    rw [part_sign,part_sign,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((Meter.post _ _).P _),Nine.both]
    apply D.hit _ _ e.1
    intro a b ha hb
    rw [Prod.mk.injEq] at hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have q := e.2 a b t' hb.1
    exact Bool.false_ne_true (by grind)

set_option maxHeartbeats 1800000 in
theorem pass (z : Tested (w:=w) τ r s u c j) :
    Bud.Signal (signed (alice D j.witness) j.axis j.side) j.axis (flip (bob D (Fin.castAdd t j.column)))
      (flip (bob D j.replacement)) true T (5/2*δ) := by
  obtain ⟨f,g,h,k,fa,ga,ha,ka⟩ := z
  let Y := Fin.castAdd t j.column
  have A : (matchCost (w:=w) τ r (s.p.x j.control) (s.p.y Y) : ℝ) ≤ 320000 :=
    by exact_mod_cast fa
  have B : (matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) : ℝ) ≤ 150000 :=
    by exact_mod_cast ga
  have C : (matchCost (w:=w) τ r j.surrogate (s.p.y j.replacement) : ℝ) ≤ 190000 :=
    by exact_mod_cast ha
  have K : 283*(hitCost (w:=w) τ r j.surrogate (s.p.y Y) : ℝ) ≤ 26000*2000 :=
    by exact_mod_cast ka
  have p := D.nonneg
  have b := Fern.link D _ _ _ _ _ g
  refine Bud.signal (alice D j.control) _ _ _ j.root _ true _ (by positivity) ?_ ?_ ?_
  · rw [first]
    exact (Harbor.same D _ _ _ _ f).mono (by linarith only [mul_le_mul_of_nonneg_right A p,p])
  · rw [second,chosen]
    exact b.mono (by linarith only [mul_le_mul_of_nonneg_right B p,p])
  · rw [first,second,chosen]
    have e := (b.trans (Fern.link D _ _ _ _ _ h).symm).rproj
      (part_proj (bob D Y) 1 true)
    rw [Matrix.mul_assoc,Matrix.mul_assoc (part (plain (D.a _)) _ _)] at e
    exact (e.trans (cut D _ _ _ _ k)).mono (by linarith only [mul_le_mul_of_nonneg_right B p,mul_le_mul_of_nonneg_right C p,mul_le_mul_of_nonneg_right K p])

#print axioms cut
#print axioms pass
end
end MIPStar.Connes.Phase3Small.Bloom
