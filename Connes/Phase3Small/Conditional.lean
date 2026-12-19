import Connes.Phase3Small.Entry

/-! A restricted sign comparison is the ordinary two-block estimate
applied to the state after projecting onto the exposed branch. -/
namespace MIPStar.Connes.Phase3Small.Mask
open Square Matrix
open Double (Test Letter bitA bitB cut other)
open Duo (Site edge)
open Mux (Meter)
open Nine (twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
  {s : Aligned w.p c T δ}

theorem same_post {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : Meter I d) (f : I → A) (g : I → B) (a : I)
    (h : ∀ i, f i = f a ↔ g i = g a) :
    (p.post f).P (f a) = (p.post g).P (g a) := by
  change p.bunch f _ = p.bunch g _
  unfold Meter.bunch
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h]

theorem split_left {f g : I → Label} {x z : Bits} {a : I}
    (r : Meter Letter d) (h : Branch f g x z a) :
    (report r f).P (f a) = (cut r z).P (z a) * (report r g).P (g a) := by
  rw [report,report,cut,Nine.both]
  apply same_post _ f (fun i => (z i,g i)) a
  intro i
  simp only [h.2.1,Prod.mk.injEq]
  rw [and_comm]

theorem split_right {f g : I → Label} {x z : Bits} {a : I}
    (r : Meter Letter d) (h : Branch f g x z a) :
    (report r f).P (f a) = (report r g).P (g a) * (cut r z).P (z a) := by
  rw [report,report,cut,Nine.both]
  apply same_post _ f (fun i => (g i,z i)) a
  intro i
  simp only [h.2.1,Prod.mk.injEq]

variable (t : Deep w s)
include t

theorem direct_left (u v : Site) (i : I) (j : J) (a : w.p.w.col v = j)
    (h : edge u v)
    (z : Branch (w.left u) (w.p.left u) (bitA (w.p.a u).1) (bitA j) i)
    (q : ∀ y z, w.right v y = w.right v z →
      bitB j (w.p.w.row u) y = bitB j (w.p.w.row u) z) :
    Square.Close (2*δ) ((report (s.p u) (w.left u)).P (w.left u i)*T)
      ((report (s.p u) (w.p.left u)).P (w.p.left u i)*T*
        (cut (s.q v) (bitB j (w.p.w.row u))).P (bitA j i)) := by
  let f := bitA j
  let g := bitB j (w.p.w.row u)
  let P := (report (s.p u) (w.p.left u)).P (w.p.left u i)
  have m (x y : Bool) (d : x ≠ y) :
      size ((cut (s.p u) f).P x*(P*T)*(cut (s.q v) g).P y) ≤ δ := by
    rw [← Matrix.mul_assoc]
    unfold P
    rw [cut,report,cut,Nine.both,twice,twice]
    apply t _ _ h
    intro α β hα hβ
    simp only [Function.comp_apply,Prod.mk.injEq] at hα hβ
    rw [test,decide_eq_false_iff_not]
    rintro ⟨l,r,hl,hr,hc,_⟩
    rw [Frame.cross,a] at hc
    exact d (hα.1.symm.trans ((z.2.2 _ _ hα.2 hl.symm).trans
      (hc.trans ((q _ _ hr).trans hβ))))
  have l := m (f i) (!(f i)) (by cases f i <;> decide)
  have r := m (!(f i)) (f i) (by cases f i <;> decide)
  rw [other] at l r
  rw [split_left _ z,Matrix.mul_assoc]
  exact Nine.two_blocks l r

theorem direct_right (u v : Site) (i : I) (j : J) (a : w.p.w.row u = j)
    (h : edge u v)
    (z : Branch (w.right v) (w.p.right v) (bitB (w.p.w.col v) (w.p.b v).1)
      (bitB (w.p.w.col v) j) i)
    (q : ∀ y z, w.left u y = w.left u z →
      bitA (w.p.w.col v) y = bitA (w.p.w.col v) z) :
    Square.Close (2*δ) ((cut (s.p u) (bitA (w.p.w.col v))).P
        (bitB (w.p.w.col v) j i)*(T*(report (s.q v) (w.p.right v)).P (w.p.right v i)))
      (T*(report (s.q v) (w.right v)).P (w.right v i)) := by
  let f := bitA (w.p.w.col v)
  let g := bitB (w.p.w.col v) j
  let Q := (report (s.q v) (w.p.right v)).P (w.p.right v i)
  have m (x y : Bool) (d : x ≠ y) :
      size ((cut (s.p u) f).P x*(T*Q)*(cut (s.q v) g).P y) ≤ δ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Q]
    unfold Q
    rw [cut,report,cut,Nine.both,twice,twice]
    apply t _ _ h
    intro α β hα hβ
    simp only [Function.comp_apply,Prod.mk.injEq] at hα hβ
    rw [test,decide_eq_false_iff_not]
    rintro ⟨l,r,hl,hr,hc,_⟩
    rw [Frame.cross,a] at hc
    exact d (hα.symm.trans ((q _ _ hl.symm).trans
      (hc.trans ((z.2.2 _ _ hβ.1 hr.symm).symm.trans hβ.2))))
  have l := m (g i) (!(g i)) (by cases g i <;> decide)
  have r := m (!(g i)) (g i) (by cases g i <;> decide)
  rw [other] at l r
  rw [split_right _ z,← Matrix.mul_assoc T]
  exact Nine.two_blocks l r

#print axioms direct_left
#print axioms direct_right
end
end MIPStar.Connes.Phase3Small.Mask
