import Connes.Phase3Wing.RayRelay

namespace MIPStar.Connes.Phase3Wing.Ray.Pack
open Square Matrix AltPort Finset Phase3Small
open Duo (Site edge)
open Double (Test bitA bitB cut)
open Nine (read_pull)
open Phase3Small.Beam (flip near)
noncomputable section
abbrev _root_.MIPStar.Connes.Phase3Wing.Ray.Pack {d k : ℕ} (w : Mask) (c : Test) (T : Rect d k) (δ : ℝ) := Lantern.Split w c T δ
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask} {c : Test}
    (D : Pack w c T δ) (p : Sector.Peak D.s.rates)
    (r : Transfer (Beam.gauge D.s p) p)

theorem fine_price (u v : Site) :
    2001/1000*price (Beam.gauge D.s p) p u.1 v.1 u.2 v.2 + 41/10*D.β ≤
      (Beam.units u v : ℝ)*(72/100*δ) :=
  bill (Beam.gauge D.s p) p D.ha D.cost D.s.pos D.sp _ _

include D in
theorem cap (u v : Site) :
    (Beam.units u v : ℝ)*(72/100*δ) ≤ 88*(72/100*δ) := by
  have : Beam.units u v ≤ 88 := by unfold Beam.units Orbit.units; split_ifs <;> decide
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (mul_nonneg (by norm_num) D.s.pos)

theorem coarse_price (u v : Site) :
    2001/1000*price (Beam.gauge D.s p) p u.1 v.1 u.2 v.2 + 3*D.β ≤ 88*(72/100*δ) := by
  linarith only [D.fine_price p u v,D.cap u v,D.hb]

theorem accept (u v : Site) (e : edge u v) (a b : Double.Letter)
    (h : w.p.test c u v a b = false) : w.test c u v a b = false := by
  have k := w.weaker c (x:=u.1) (y:=v.1) (a:=(u.2,a)) (b:=(v.2,b))
    (by simp only [Frame.check,h,Bool.and_false])
  simpa only [Mask.check,decide_eq_true e,Bool.true_and] using k

theorem comparison (u v : Site) (e : w.p.link u v) (b : Bool) :
    Square.Close ((Beam.priceAt u v : ℝ)*(72/100*δ))
      ((cut (r.left (flip u) ((D.s.p u.1).post Prod.snd)) (bitA (w.p.w.col v))).P b*r.state)
      (r.state*(cut (r.right (flip v) ((D.s.q v.1).post Prod.snd))
        (bitB (w.p.w.col v) (w.p.w.row u))).P b) := by
  simp only [cut,Nine.twice,Transfer.left,Transfer.right,read_pull]
  apply Square.Close.mono _ (D.fine_price p (flip u) (flip v))
  apply r.priced _ _ _ _ (near _ _ e.1) b D.hb
  intro i j e'
  rw [Nine.twice,Nine.twice,Beam.cell]
  apply D.preimage u.1 v.1 u.2 v.2 e.1
  intro a t ha ht
  apply accept _ _ e.1
  rw [Frame.test,decide_eq_false_iff_not]
  rintro ⟨l,y,h₁,h₂,h₃,_⟩
  exact e' (ha.symm.trans ((e.2.1 l _ h₁).symm.trans (h₃.trans ((e.2.2 y _ h₂).trans ht))))

def first : Aligned w.p c r.state (88*(72/100*δ)) where
  p u := r.left (flip u) ((D.s.p u.1).post Prod.snd)
  q v := r.right (flip v) ((D.s.q v.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) (mul_nonneg (by norm_num) D.s.pos)
  hit := by
    intro α β _ _ _ _ u v e f g a b z
    rw [Transfer.left,Transfer.right,read_pull,read_pull]
    apply le_trans _ (D.coarse_price p (flip u) (flip v))
    apply r.send _ _ (near _ _ e) _ _ a b D.hb
    rw [Nine.twice,Nine.twice,Beam.cell]
    apply D.preimage u.1 v.1 u.2 v.2 e
    exact fun i j hi hj => accept _ _ e _ _ (z i j hi hj)
  single u v e b := (D.comparison p r u v e b).mono (D.cap (flip u) (flip v))

theorem deep : Mask.Deep w (D.first p r) := by
  intro α β _ _ _ _ u v e f g a b z
  simp only [first,Transfer.left,Transfer.right,read_pull]
  apply le_trans _ (D.coarse_price p (flip u) (flip v))
  apply r.send _ _ (near _ _ e) _ _ a b D.hb
  rw [Nine.twice,Nine.twice,Beam.cell]
  exact D.preimage u.1 v.1 u.2 v.2 e f g a b z

theorem profile : Beam.Profile (D.first p r) := D.comparison p r

#print axioms profile
#print axioms deep
end
end MIPStar.Connes.Phase3Wing.Ray.Pack
