import Connes.Phase3Small.TiltCompare

/-! A simultaneous conditional comparison on the left is allowed.
The opposite branch still reaches its own center directly. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix Mask
open Double (Test Letter Slot bitA bitB cut)
open Duo (Site edge)
open Mux (Meter)

structure Paths (w : Mask) (r : w.p.Centers) : Prop where
  left : ∀ u i, Same (w.left u) (w.p.left u) i ∨
    ∃ v a p b, matchOn (w:=w) r u i v a p b
  right : ∀ v i, ∃ j a b p, Spur.exit w r v i j a b p

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s) (r : w.p.Centers) (z : Paths w r)
include t z

theorem rejoin_right (v : Site) (i : I) :
    Square.Close (13*δ)
      (T * (report (s.q (r.y (w.p.w.col v))) (w.right v)).P (w.right v i))
      (T * (report (s.q v) (w.right v)).P (w.right v i)) := by
  obtain ⟨j,a,b,p,h|⟨q,ha,e,l,h₁⟩⟩ := z.right v i
  · unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact (s.right r v i).mono (by linarith only [s.pos])
  have w₁ := s.along _ v (r.last v).1 (bitB (w.p.w.col v) (w.p.b v).1 i)
  have w₂ := s.along _ _ (r.cells (w.p.b v).1 (w.p.w.col v)) (bitB (w.p.w.col v) (w.p.b v).1 i)
  rw [r.rx] at w₁
  rw [r.rx,r.cy] at w₂
  have co := w₂.symm.trans w₁
  unfold cut at co
  rw [← same_post _ _ _ _ q.1,← same_post _ _ _ _ q.1] at co
  have link := direct_right t a v i j ha e q l
  have cell := s.along a (r.y (w.p.w.col v)) ⟨p,b,h₁⟩ (bitB (w.p.w.col v) j i)
  rw [ha,r.cy] at cell
  have shift := co.lproj ((cut (s.p a) (bitA (w.p.w.col v))).proj (bitB (w.p.w.col v) j i))
  have join := cell.rproj ((report (s.q (r.y (w.p.w.col v))) (w.p.right v)).proj (w.p.right v i))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← split_left _ q] at join
  exact ((join.symm.trans shift).trans link).mono (by linarith only [s.pos])

#print axioms rejoin_right
end
end MIPStar.Connes.Phase3Small.Tilt
