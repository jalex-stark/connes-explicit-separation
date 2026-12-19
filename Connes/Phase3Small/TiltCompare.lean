import Connes.Phase3Small.TiltPair

/-! A conditional match can be completed when its opposite endpoint
also has a branch comparison with a regular representative of this row. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix Mask
open Double (Test Letter bitA bitB cut)
open Duo (Site edge)
open Mux (Meter)

variable {w : Mask} (r : w.p.Centers)
def matchOn (u : Site) (i : I) (v a p : Site) (b : I) : Prop :=
  let j := (w.p.a u).1
  let m := w.p.w.col v
  let x := w.p.w.row u
  x ≠ 0 ∧ j ≠ m ∧ bitA j i = true ∧ (w.p.b v).1 = 0 ∧ bitB m 0 b = true ∧
  Branch (w.left u) (w.p.left u) (bitA j) (bitA m) i ∧
  Branch (w.right v) (w.p.right v) (bitB m (w.p.b v).1) (bitB m x) b ∧
  bitA m i = bitB m x b ∧ edge u v ∧ w.p.link (r.x 0) v ∧
  w.p.link (r.x x) (r.y j) ∧ w.p.link u (r.y j) ∧
  w.p.w.row a = x ∧ w.p.w.col p = m ∧ w.p.link (r.x x) p ∧ w.p.link a p ∧
  edge a v ∧ (∀ y z, w.left a y = w.left a z → bitA m y = bitA m z)

instance (u : Site) (i : I) (v a p : Site) (b : I) :
    Decidable (matchOn (w:=w) r u i v a p b) := by
  unfold matchOn
  dsimp only
  infer_instance

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s)

include t in
theorem compare (u : Site) (i : I) (v a p : Site) (b : I)
    (g : matchOn (w:=w) r u i v a p b) :
    Square.Close (78*δ)
      ((report (s.p (r.x (w.p.w.row u))) (w.left u)).P (w.left u i) * T)
      ((report (s.p u) (w.left u)).P (w.left u i) * T) := by
  obtain ⟨h₁,h₂,hit,first,bv,z,q,e,h,w₀,m₁,m₂,ha,hp,hx,hy,ev,k'⟩ := g
  let x := w.p.w.row u
  let j := (w.p.a u).1
  let m := w.p.w.col v
  let P := report (s.p (r.x x)) (w.p.left u)
  let S := report (s.p u) (w.p.left u)
  let H := report (s.q v) (w.p.right v)
  let W := report (s.q v) (w.right v)
  let L := report (s.p (r.x x)) (w.left u)
  let D := report (s.p u) (w.left u)
  have m' : Square.Close (2*δ) (P.P (w.p.left u i)*T) (S.P (w.p.left u i)*T) := by
    have c := s.single _ _ m₁ (bitA j i)
    have f := s.single _ _ m₂ (bitA j i)
    rw [r.rx,r.cy] at c
    rw [r.cy] at f
    have o := c.trans f.symm
    unfold cut at o
    rw [← same_post _ _ _ _ z.1,← same_post _ _ _ _ z.1] at o
    exact o.mono (by linarith)
  have near : Square.Close δ
      (((s.square r).p 0).pick (fun y => decide (Win.sign y m = true))*T)
      (T*H.P (w.p.right v b)) := by
    have c := s.single _ _ w₀ (bitB m 0 b)
    rw [r.rx] at c
    have z' := q.1
    rw [first] at z'
    unfold cut at c
    rw [← same_post _ _ _ _ z',bv] at c
    rw [Aligned.square,pick_obs]
    exact c
  have h' := fork (s.square r) h₁ h₂ near
  apply lift (L.proj _) (D.proj _) (H.proj _) _ _ _ m' h'
  · have r' := restrict t u v i b m rfl h z q e
    have p' := m'.rproj (W.proj (w.right v b))
    rw [Matrix.mul_assoc,Matrix.mul_assoc] at p'
    have z' := direct_right t a v b x ha ev q k'
    rw [← e] at z'
    have c := s.single _ _ hx (bitA m i)
    have f := s.single _ _ hy (bitA m i)
    rw [r.rx,hp] at c
    rw [ha,hp] at f
    have l := (c.trans f.symm).rproj (H.proj (w.p.right v b))
    rw [Matrix.mul_assoc,Matrix.mul_assoc] at l
    have p'':= (l.trans z').lproj (P.proj (w.p.left u i))
    rw [← Matrix.mul_assoc,← split_right _ z] at p''
    exact ((p''.trans p').trans r'.symm).mono (by linarith)
  · unfold L P
    rw [split_left _ z,Matrix.mul_assoc,P.ok.idem]
  · unfold D S
    rw [split_left _ z,Matrix.mul_assoc,S.ok.idem]
  · change (((s.square r).p x).row j).val = _
    rw [Obs.row,Snap.signed,Aligned.square,pick_obs]
    unfold P report
    rw [same_post _ _ _ _ z.1,hit]
    rfl

#print axioms compare
end
end MIPStar.Connes.Phase3Small.Tilt
