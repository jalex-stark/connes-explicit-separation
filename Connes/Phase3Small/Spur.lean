import Connes.Phase3Small.BranchPaths

/-! Transfer a branch by going directly back to its own center.
For a left site, the second revealed sign need not reach the chosen
column center. It suffices that the supporting column has a three-edge
path to the row representative. The other direction is symmetric. -/
namespace MIPStar.Connes.Phase3Small.Spur
open Square Matrix Mask
open Double (Test Letter Slot bitA bitB cut)
open Duo (Site edge)
open Mux (Meter)

variable (g : Mask) (r : g.p.Centers)

def enter (u : Site) (i : I) (j : J) (a b p : Site) : Prop :=
  Same (g.left u) (g.p.left u) i ∨
    (Branch (g.left u) (g.p.left u) (bitA (g.p.a u).1) (bitA j) i ∧
    g.p.w.col b = j ∧ edge u b ∧
    (∀ y z, g.right b y = g.right b z → bitB j (g.p.w.row u) y = bitB j (g.p.w.row u) z) ∧
    g.p.bridge (r.x (g.p.w.row u)) b a p)

def exit (v : Site) (i : I) (j : J) (a b p : Site) : Prop :=
  Same (g.right v) (g.p.right v) i ∨
    (Branch (g.right v) (g.p.right v) (bitB (g.p.w.col v) (g.p.b v).1)
      (bitB (g.p.w.col v) j) i ∧
    g.p.w.row a = j ∧ edge a v ∧
    (∀ y z, g.left a y = g.left a z → bitA (g.p.w.col v) y = bitA (g.p.w.col v) z) ∧
    g.p.bridge a (r.y (g.p.w.col v)) p b)

instance (u : Site) (i : I) (j : J) (a b p : Site) : Decidable (enter g r u i j a b p) :=
  by unfold enter; infer_instance
instance (u : Site) (i : I) (j : J) (a b p : Site) : Decidable (exit g r u i j a b p) :=
  by unfold exit; infer_instance

structure Paths : Prop where
  left : ∀ u i, ∃ j a b p, enter g r u i j a b p
  right : ∀ v i, ∃ j a b p, exit g r v i j a b p

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s) (r : w.p.Centers) (z : Paths w r)
include t z

theorem rejoin_left (u : Site) (i : I) :
    Square.Close (13*δ)
      ((report (s.p (r.x (w.p.w.row u))) (w.left u)).P (w.left u i) * T)
      ((report (s.p u) (w.left u)).P (w.left u i) * T) := by
  obtain ⟨j,a,b,p,h|⟨q,hb,e,l,h₁⟩⟩ := z.left u i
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
  have cell := s.along (r.x (w.p.w.row u)) b ⟨a,p,h₁⟩ (bitA j i)
  rw [r.rx,hb] at cell
  have shift := co.rproj ((cut (s.q b) (bitB j (w.p.w.row u))).proj (bitA j i))
  have join := cell.lproj ((report (s.p (r.x (w.p.w.row u))) (w.p.left u)).proj (w.p.left u i))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← split_right _ q] at join
  exact ((join.trans shift).trans link.symm).mono (by linarith only [s.pos])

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

#print axioms rejoin_left
#print axioms rejoin_right
end
end MIPStar.Connes.Phase3Small.Spur
