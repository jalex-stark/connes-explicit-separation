import Connes.Phase3Small.TiltLift

/-! Compare two signs when each endpoint reports it on only one
side of its own first comparison. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix Mask
open Double (Test Letter bitA bitB cut other)
open Duo (Site edge)
open Mux (Meter)
open Nine (twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s)

include t in
theorem restrict (u v : Site) (i b : I) (j : J) (a : w.p.w.col v = j)
    (h : edge u v)
    (z : Branch (w.left u) (w.p.left u) (bitA (w.p.a u).1) (bitA j) i)
    (q : Branch (w.right v) (w.p.right v) (bitB j (w.p.b v).1) (bitB j (w.p.w.row u)) b)
    (m : bitA j i = bitB j (w.p.w.row u) b) :
    let H := (report (s.q v) (w.p.right v)).P (w.p.right v b)
    Square.Close (2*δ) ((report (s.p u) (w.left u)).P (w.left u i)*(T*H))
      ((report (s.p u) (w.p.left u)).P (w.p.left u i)*
        (T*(report (s.q v) (w.right v)).P (w.right v b))) := by
  let f := bitA j
  let g := bitB j (w.p.w.row u)
  let P := (report (s.p u) (w.p.left u)).P (w.p.left u i)
  let H := (report (s.q v) (w.p.right v)).P (w.p.right v b)
  have e (x y : Bool) (n : x ≠ y) :
      size ((cut (s.p u) f).P x*(P*(T*H))*(cut (s.q v) g).P y) ≤ δ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc _ T H,Matrix.mul_assoc _ H]
    unfold P H
    rw [cut,report,report,cut,Nine.both,Nine.both,twice,twice]
    apply t _ _ h
    intro α β hα hβ
    simp only [Function.comp_apply,Prod.mk.injEq] at hα hβ
    rw [Mask.test,decide_eq_false_iff_not]
    rintro ⟨l,r,hl,hr,hc,_⟩
    rw [Frame.cross,a] at hc
    exact n (hα.1.symm.trans ((z.2.2 _ _ hα.2 hl.symm).trans
      (hc.trans ((q.2.2 _ _ hβ.1 hr.symm).symm.trans hβ.2))))
  have l := e (f i) (!(f i)) (by cases f i <;> decide)
  have r := e (!(f i)) (f i) (by cases f i <;> decide)
  rw [other] at l r
  dsimp only
  rw [split_left _ z,split_right _ q,← m,Matrix.mul_assoc,← Matrix.mul_assoc T,
    ← Matrix.mul_assoc _ _ ((cut (s.q v) _).P _)]
  exact Nine.two_blocks l r

#print axioms restrict
end
end MIPStar.Connes.Phase3Small.Tilt
