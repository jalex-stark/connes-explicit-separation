import Connes.Phase3Small.BranchPaths

namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix
open Double (Test Letter Slot bitA bitB cut marks yes)
open Duo (Site)
open Mux (Meter)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s) (r : w.p.Centers) (z : w.Paths r)

include t in
theorem raw {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (u v : Slot) (h : w.usable u v)
    (f : I → A) (g : I → B) (a : A) (b : B)
    (bad : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ δ := by
  rw [report,report,twice,twice,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (((s.q v.1).post _).P b), Nine.both,Nine.both]
  apply t _ _ h.1.1
  rintro ⟨e,i⟩ ⟨m,j⟩ h₁ h₂
  simp only [Prod.mk.injEq,Function.comp_apply] at h₁ h₂
  rw [Mask.test,decide_eq_false_iff_not]
  rintro ⟨a',b',x,y,hx,q⟩
  obtain ⟨rfl,rfl⟩ := h.2 _ _ (x.trans h₁.2) (y.trans h₂.1) hx
  exact Bool.false_ne_true ((bad i j h₁.1 h₂.2).symm.trans q)

include t z
theorem replace (u v : Site) (a b : I) :
    Square.Close (26*δ)
      ((report (s.p (r.x (w.p.w.row u))) (w.left u)).P (w.left u a) *
        T * (report (s.q (r.y (w.p.w.col v))) (w.right v)).P (w.right v b))
      ((report (s.p u) (w.left u)).P (w.left u a) *
        T * (report (s.q v) (w.right v)).P (w.right v b)) := by
  have x := (move_left t r z u a).rproj
    ((report (s.q (r.y (w.p.w.col v))) (w.right v)).proj (w.right v b))
  have y := (move_right t r z v b).lproj ((report (s.p u) (w.left u)).proj (w.left u a))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at y
  exact (x.trans y).mono (by linarith)

theorem exact_pair (u v : Slot) (h : w.usable u v) :
    Square.Close (29*δ)
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2)
      ((report (s.p u.1) (w.left u.1)).P (w.left u.1 u.2) *
        T * (report (s.q v.1) (w.right v.1)).P (w.right v.1 v.2)) := by
  let P := (s.p (r.x (w.p.w.row u.1))).post Prod.fst
  let Q := (s.q (r.y (w.p.w.col v.1))).post Prod.fst
  have path := s.along _ _ (r.cells (w.p.w.row u.1) (w.p.w.col v.1)) (bitA (w.p.w.col v.1) u.2)
  rw [r.rx,r.cy] at path
  have x := both P Q (w.left u.1) (w.right v.1) (bitA (w.p.w.col v.1))
    (bitB (w.p.w.col v.1) (w.p.w.row u.1)) u.2 v.2 h.1.2 h.2 path
  exact (x.trans (replace t r z u.1 v.1 u.2 v.2)).mono (by linarith)

#print axioms exact_pair
theorem local_bound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot) (h : w.usable u v) (f : I → A) (g : I → B) (a : A) (b : B)
    (bad : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      (((s.square r).p (w.p.w.row u.1)).P u.2 * T * ((s.square r).q (w.p.w.col v.1)).P v.2) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ 30*δ := by
  have reach := (((exact_pair t r z u v h).lproj
    (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
  apply reach.trans
  have m := raw t u v h f g a b bad
  linarith only [m]

#print axioms local_bound
end
end MIPStar.Connes.Phase3Small.Mask
