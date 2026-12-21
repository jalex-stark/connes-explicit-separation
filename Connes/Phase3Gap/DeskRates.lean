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

end
end MIPStar.Connes.Phase3Gap.DPrice
