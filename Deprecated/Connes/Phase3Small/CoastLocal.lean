import Deprecated.Connes.Phase3Small.CoastReport

namespace MIPStar.Connes.Phase3Small.Coast
open Square Matrix
open Double (Test Slot bitA bitB)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    {s : Aligned w.p c T (88*δ)} (q : Grain.Profile s) (hd : 0 ≤ δ)
    (t : Mask.Deep w s) (r : w.p.Centers) (z : w.Paths r) (fit : Grain.Fits r)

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
end MIPStar.Connes.Phase3Small.Coast
