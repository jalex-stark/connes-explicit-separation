import Connes.Phase3Small.Conditional

/-! Carry a restricted report to the central cell. The first sign can
always be read. For the second sign, start at the branch projection,
move to a comparison on the far side, and centralize the first sign
while leaving the other comparison fixed. -/
namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix
open Double (Test Letter Slot bitA bitB cut)
open Duo (Site)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s) (r : w.p.Centers) (z : w.Paths r)
include t z

theorem move_left (u : Site) (i : I) :
    Square.Close (13*δ)
      ((report (s.p (r.x (w.p.w.row u))) (w.left u)).P (w.left u i) * T)
      ((report (s.p u) (w.left u)).P (w.left u i) * T) := by
  obtain ⟨j,a,b,h|⟨q,ha,hb,e,l,h₁,h₂⟩⟩ := z.left u i
  · unfold report
    rw [same_post _ _ _ _ h,same_post _ _ _ _ h]
    exact (s.left r u i).mono (by linarith only [s.pos])
  have v := s.along u _ (r.first u).1 (bitA (w.p.a u).1 i)
  have v' := s.along _ _ (r.cells (w.p.w.row u) (w.p.a u).1) (bitA (w.p.a u).1 i)
  rw [r.cy] at v
  rw [r.rx,r.cy] at v'
  have co := v'.trans v.symm
  unfold cut at co
  rw [← same_post _ _ _ _ q.1,← same_post _ _ _ _ q.1] at co
  have link := direct_left t u b i j hb e q l
  have y := s.single a b h₁ (bitA j i)
  have x := s.single a (r.y j) h₂ (bitA j i)
  rw [ha,hb] at y
  rw [ha,r.cy] at x
  have pass := (y.symm.trans x).lproj ((report (s.p u) (w.p.left u)).proj (w.p.left u i))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at pass
  have shift := co.rproj ((cut (s.q (r.y j)) (bitB j (w.p.w.row u))).proj (bitA j i))
  have cell := s.along _ _ (r.cells (w.p.w.row u) j) (bitA j i)
  rw [r.rx,r.cy] at cell
  have join := cell.lproj ((report (s.p (r.x (w.p.w.row u))) (w.p.left u)).proj (w.p.left u i))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← split_right _ q] at join
  exact (((join.trans shift).trans pass.symm).trans link.symm).mono (by linarith)

theorem move_right (v : Site) (i : I) :
    Square.Close (13*δ)
      (T * (report (s.q (r.y (w.p.w.col v))) (w.right v)).P (w.right v i))
      (T * (report (s.q v) (w.right v)).P (w.right v i)) := by
  obtain ⟨j,a,b,h|⟨q,ha,hb,e,l,h₁,h₂⟩⟩ := z.right v i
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
  have x := s.single a b h₁ (bitB (w.p.w.col v) j i)
  have y := s.single (r.x j) b h₂ (bitB (w.p.w.col v) j i)
  rw [ha,hb] at x
  rw [r.rx,hb] at y
  have pass := (y.trans x.symm).rproj ((report (s.q v) (w.p.right v)).proj (w.p.right v i))
  rw [Matrix.mul_assoc,Matrix.mul_assoc] at pass
  have shift := co.lproj ((cut (s.p (r.x j)) (bitA (w.p.w.col v))).proj (bitB (w.p.w.col v) j i))
  have cell := s.along _ _ (r.cells j (w.p.w.col v)) (bitB (w.p.w.col v) j i)
  rw [r.rx,r.cy] at cell
  have join := cell.rproj ((report (s.q (r.y (w.p.w.col v))) (w.p.right v)).proj (w.p.right v i))
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← split_left _ q] at join
  exact (((join.symm.trans shift).trans pass).trans link).mono (by linarith)

#print axioms move_left
#print axioms move_right
end
end MIPStar.Connes.Phase3Small.Mask
