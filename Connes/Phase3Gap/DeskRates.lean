import Connes.Phase3Gap.Desk

open MIPStar.Connes.Phase3Small
open MIPStar.Connes.Phase3Small.Beam (Profile Efficient price short startCost closeCost)

namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Matrix
open Duo (Site)
open Double (Test Slot)
open Mask (same_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : w.Paths r) (f : Fits r)

def lprice (u : Slot) :=
  if r.x (w.p.w.row u.1) = u.1 then 0 else
  if Mask.Same (w.left u.1) (w.p.left u.1) u.2 then left r u.1 else 1144

def rprice (v : Slot) :=
  if r.y (w.p.w.col v.1) = v.1 then 0 else
  if Mask.Same (w.right v.1) (w.p.right v.1) v.2 then right r v.1 else 1144

def radius (u v : Slot) := lprice (w:=w) r u + rprice (w:=w) r v + central (w.p.w.row u.1) (w.p.w.col v.1) + 88

include q hd t z f

theorem move_left (u : Slot) :
    Square.Close ((lprice (w:=w) r u : ℝ)*δ)
      ((report (s.p (r.x (w.p.w.row u.1))) (w.left u.1)).P (w.left u.1 u.2) * T)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) * T) := by
  unfold lprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_left q hd r f u.1 u.2
  exact (Mask.move_left t r z u.1 u.2).mono (by push_cast; linarith)

theorem move_right (v : Slot) :
    Square.Close ((rprice (w:=w) r v : ℝ)*δ)
      (T * (report (s.q (r.y (w.p.w.col v.1))) (w.right v.1)).P (w.right v.1 v.2))
      (T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  unfold rprice
  split
  · rename_i h
    rw [h,Nat.cast_zero,zero_mul]
    exact Square.Close.refl _
  split
  · rename_i h
    unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact from_right q hd r f v.1 v.2
  exact (Mask.move_right t r z v.1 v.2).mono (by push_cast; linarith)

#print axioms move_left
#print axioms move_right
end
end MIPStar.Connes.Phase3Gap.DPrice

namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Matrix
open Double (Test Slot bitA bitB)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : w.Paths r) (fit : Fits r)

include q hd t z fit

theorem exact_pair (u v : Slot) (h : w.usable u v) :
    Square.Close (((radius (w:=w) r u v : ℝ)-88)*δ)
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  let P := (s.p (r.x (w.p.w.row u.1))).post Prod.fst
  let Q := (s.q (r.y (w.p.w.col v.1))).post Prod.fst
  have path := step q hd r fit (w.p.w.row u.1) (w.p.w.col v.1) (bitA (w.p.w.col v.1) u.2)
  have x := both P Q (w.left u.1) (w.right v.1) (bitA (w.p.w.col v.1))
    (bitB (w.p.w.col v.1) (w.p.w.row u.1)) u.2 v.2 h.1.2 h.2 path
  have l := (move_left q hd t r z fit u).rproj
    ((report (s.q (r.y (w.p.w.col v.1))) (w.right v.1)).proj (w.right v.1 v.2))
  have k := (move_right q hd t r z fit v).lproj
    ((report (s.p u.1) (w.left u.1)).proj (w.left u.1 u.2))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at k
  exact (x.trans (l.trans k)).mono (by unfold radius; push_cast; linarith)

theorem local_bound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot) (h : w.usable u v) (f : I → A) (g : I → B) (a : A) (b : B)
    (bad : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ (radius (w:=w) r u v : ℝ)*δ := by
  have reach := (((exact_pair q hd t r z fit u v h).lproj
    (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
  apply reach.trans
  have m := Mask.raw t u v h f g a b bad
  linarith only [m]

#print axioms local_bound
end
end MIPStar.Connes.Phase3Gap.DPrice

namespace MIPStar.Connes.Phase3Gap.DPrice
open Square Matrix
open Double (Test Slot)

open Wide (lo)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} (r : w.p.Centers)

def speed (x j : J) (a b : I) : ℕ :=
  if lo j b = 0 then
    if x = 0 then if a = 0 then 1146 else 3632 else 5598
  else if x = 0 then 3632 else if x = 1 ∨ lo j b = 0 then 7656 else 10824

def charge (u v : Slot) :=
  speed (row (w.p.w.row u.1)) (w.p.w.col v.1) u.2 (labels (w.p.w.col v.1) v.2)

def matchCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 41*radius (w:=w) r u v

def hitCost (u v : Slot) : ℕ :=
  10*charge (w:=w) u v + 30*radius (w:=w) r u v

theorem drift (i j : J) (a b : I) (hd : 0 ≤ δ) :
    201/100 * price i j a b (512*δ) (17*δ) (557*δ) ≤ ↑(speed i j a b)*δ := by
  unfold price speed
  split
  · split
    · split
      · unfold startCost short; push_cast; linarith only [hd]
      · unfold Orbit.initial; push_cast; linarith only [hd]
    unfold closeCost short; push_cast; linarith only [hd]
  unfold Orbit.price
  split
  · unfold Orbit.initial; push_cast; linarith only [hd]
  split
  · unfold Orbit.brief Orbit.cost; push_cast; linarith only [hd]
  unfold Orbit.cost; push_cast; linarith only [hd]

def scale (u v : Slot) (δ : ℝ) :=
  201/100 * price (row (w.p.w.row u.1)) (w.p.w.col v.1) u.2
    (labels (w.p.w.col v.1) v.2) (512*δ) (17*δ) (557*δ)

theorem scale_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ ≤ ↑(charge (w:=w) u v)*δ :=
  drift _ _ _ _ hd

theorem agree_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 41/10*((radius (w:=w) r u v : ℝ)*δ) ≤
      (matchCost (w:=w) r u v : ℝ)/10*δ := by
  unfold matchCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

theorem hit_ok (u v : Slot) (hd : 0 ≤ δ) :
    scale (w:=w) u v δ + 3*((radius (w:=w) r u v : ℝ)*δ) ≤
      (hitCost (w:=w) r u v : ℝ)/10*δ := by
  unfold hitCost
  push_cast
  linarith only [scale_ok (w:=w) u v hd]

structure Rates (c : Test) (T : Rect d k) (δ : ℝ) where
  a : Slot → Meter I d
  b : Slot → Meter I k
  nonneg : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot), w.usable u v → ∀ (f : I → A) (g : I → B) (a₀ : A) (b₀ : B),
    (∀ i j, f i = a₀ → g j = b₀ → c u v i j = false) →
    size (((a u).post f).P a₀*T*((b v).post g).P b₀) ≤ (hitCost (w:=w) r u v : ℝ)/10*δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close ((matchCost (w:=w) r u v : ℝ)/10*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

#print axioms agree_ok
#print axioms hit_ok
end
end MIPStar.Connes.Phase3Gap.DPrice

namespace MIPStar.Connes.Phase3Gap.DPrice

open Square Matrix

open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
open Aligned (marks_post)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T (88*δ)} (p : Profile s) (hd : 0 ≤ δ) (t : Mask.Deep w s) (r : w.p.Centers) (paths : w.Paths r)
  (h : Fits r) (l : Orbit.Transfer (inner p hd r h))

variable (eff : Efficient l)
include t paths eff

def deliver : Rates (w:=w) r c l.state δ where
  a u := l.left (row (w.p.w.row u.1),u.2) ((s.p u.1).post Prod.snd)
  b v := l.right (w.p.w.col v.1,labels (w.p.w.col v.1) v.2) ((s.q v.1).post Prod.snd)
  nonneg := hd
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (hit_ok (w:=w) r u v hd)
    apply eff.send _ _ (cross e.1.2) _ _ a b (mul_nonneg (Nat.cast_nonneg _) hd)
    rw [twice,twice,rectangle]
    exact local_bound p hd t r paths h u v e f g a b z
  agrees := by
    intro u v e f g eq x
    rw [marks_post _ f x,marks_post _ g x,Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (agree_ok (w:=w) r u v hd)
    apply eff.priced _ _ _ _ (cross e.1.2) true (mul_nonneg (Nat.cast_nonneg _) hd)
    intro a b n
    rw [twice,twice,rectangle]
    apply local_bound p hd t r paths h u v e
    intro i j hi hj
    apply Bool.eq_false_iff.mpr
    intro good
    exact n (hi.symm.trans ((congrArg (marks x) (eq i j good)).trans hj))

#print axioms deliver
end
end MIPStar.Connes.Phase3Gap.DPrice
