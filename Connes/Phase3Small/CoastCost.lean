import Connes.Phase3Small.CoastRates
import Connes.Phase3Small.Relay

namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Double (Slot)
open Mux (Meter)
noncomputable section
variable {n m : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay n m) (c : Weft.Play n m)

def extra (x : Fin n) (y : Fin m) :=
  if s.p.pass x y = s.p.x x then 0 else
  matchCost (w:=w) r (s.p.x x) (s.via x y) + matchCost (w:=w) r (s.p.pass x y) (s.via x y)

def cost (x : Fin n) (y : Fin m) :=
  extra (w:=w) r s x y + hitCost (w:=w) r (s.p.pass x y) (s.p.y y)

def Paid (budget : ℕ) :=
  ∀ x, ∀ y ∈ c.choices x, cost (w:=w) r s x y ≤ budget

theorem certify {budget : ℕ}
    (q : ∀ x, (c.choices x).all (fun y => decide (cost (w:=w) r s x y ≤ budget)) = true) :
    Paid (w:=w) r s c budget := fun x y h => of_decide_eq_true ((List.all_eq_true.mp (q x)) y h)

variable {s c r} {d k budget : ℕ} {T : Rect d k} {δ : ℝ}
   (D : Rates (w:=w) r (s.board c) T δ) (h : s.Valid w c) (bill : Paid (w:=w) r s c budget)
include D h

theorem agree (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.row x y
    Square.Close ((extra (w:=w) r s x y : ℝ)/10*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
  dsimp only
  unfold extra
  split
  · rename_i z
    rw [z,Nat.cast_zero,zero_div,zero_mul]
    exact Square.Close.refl _
  rename_i z
  obtain ⟨_,v|⟨l,k,g,p⟩,_⟩ := h x y e
  · exact False.elim (z v)
  have a₁ := D.agrees _ _ l _ _ g a
  have a₂ := D.agrees _ _ k _ _ p a
  exact (a₁.trans a₂.symm).mono (by push_cast; linarith)

theorem lost (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    let u := s.p.pass x y
    let f := s.row x y
    size (((D.a u).post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤
      (hitCost (w:=w) r u (s.p.y y) : ℝ)/10*δ := by
  obtain ⟨k,_,g⟩ := h x y e
  apply D.hit _ _ k
  intro i j hi hj
  change j = b at hj
  subst j
  exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (bad.symm.trans (g a b i hi t))

include bill
theorem recover (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) (a b : I)
    (bad : c.check x y a b = false) :
    size ((D.a (s.p.x x)).P a*T*((D.b (s.p.y y)).post id).P b) ≤ (budget:ℝ)/10*δ := by
  let f := s.row x y
  let v := (D.a (s.p.x x))
  have t := (agree D h x y e (f a)).rproj (((D.b (s.p.y y)).post id).proj b)
  have u := t.bound
  have l := lost D h x y e a b bad
  have q : (extra (w:=w) r s x y : ℝ) + hitCost (w:=w) r (s.p.pass x y) (s.p.y y) ≤ budget := by
    exact_mod_cast bill x y e
  have top : size ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) ≤ (budget:ℝ)/10*δ :=
    u.trans (by dsimp only at l; linarith only [l,mul_le_mul_of_nonneg_right q D.nonneg])
  have t' : Square.Close ((budget:ℝ)/10*δ) ((v.post f).P (f a)*T*((D.b (s.p.y y)).post id).P b) 0 :=
    by rwa [Square.Close,sub_zero]
  have m := t'.lproj (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_zero,Square.Close,sub_zero] at m
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at m
  rw [Meter.mul_bunch,if_pos rfl] at m
  exact m

def trial : Weft.Trial c T (32*((budget:ℝ)/10*δ)) where
  P x :=
    let v := D.a (s.p.x x)
    ⟨v.P,v.ok.adj,v.ok.idem,v.ok.orth,v.ok.total⟩
  Q y := (D.b (s.p.y y)).obs id
  pos := mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) D.nonneg)
  test x y t a b z := mul_le_mul_of_nonneg_left (recover D h bill x y t a b z) (by norm_num)

#print axioms trial
end
end MIPStar.Connes.Phase3Small.Coast
