import Connes.Phase3Wing.Slender

/-! On the two activations let H = AP + PA. It commutes with both
involutions. The first compression makes H small on the positive
P branch. Restrict H further to the negative A branch. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Taper
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {δ α β η : ℝ} {T X Y : Rect d k} {a p b t : U d} {u z : U k}

def edge (p a : U d) (X : Rect d k) := odd p a X - L a (odd p a X)

theorem edge_right (p a : U d) (z : U k) (X : Rect d k) :
    edge p a (R z X) = R z (edge p a X) := by
  simp only [edge,odd,L,R,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]

theorem edge_sub (p a : U d) (X Y : Rect d k) :
    edge p a (X-Y) = edge p a X - edge p a Y := by
  simp only [edge,odd,sub_L,add_L]
  abel

theorem edge_neg (p a : U d) (X : Rect d k) : edge p a (-X) = -(edge p a X) := by
  simp only [edge,odd,inner_neg,add_L]
  abel

theorem edge_axis (p : U d) (h : a*a = 1) (X : Rect d k) :
    edge p a (L a X) = -(edge p a X) := by
  have y (T : Rect d k) : L a (L a T) = T := by rw [← L_mul,h,L_one]
  simp only [edge,odd,add_L,y]
  abel

theorem edge_close (p a : U d) (h : Square.Close δ X Y) :
    Square.Close (4*δ) (edge p a X) (edge p a Y) := by
  have m : Square.Close (δ+δ) (odd p a X) (odd p a Y) :=
    ((h.L p).L a).add ((h.L a).L p)
  rw [edge,edge,sub_eq_add_neg,sub_eq_add_neg]
  exact (m.add (m.L a).neg).mono (by linarith)

theorem edge_cap (pp : p*p = 1) (h : Foil.LayerCap T δ p a) :
    Square.Close (170560*δ) (edge p a (L p T)) (-(edge p a T)) := by
  have e : odd p a (L p T) = even p a T := by
    rw [odd,← L_mul p p,pp,L_one]; rfl
  unfold Foil.LayerCap at h
  have s := h.add (h.L a).neg
  rw [edge,e,edge,sub_eq_add_neg,sub_eq_add_neg,neg_add]
  rw [inner_neg] at s
  exact s.mono (by linarith)

theorem edge_move (pp : p*p = 1) (h : Foil.LayerCap T δ p a) (m : Step η T T b u) :
    Square.Close (170560*δ+8*η) (edge p a (L p (L b T))) (-(edge p a (L b T))) := by
  have f := edge_close p a (Square.Close.L m p)
  have j := edge_close p a (show Square.Close η (L b T) (R u T) from m)
  rw [LR,edge_right] at f
  rw [edge_right] at j
  have r := (edge_cap pp h).R u
  rw [R,R,Matrix.neg_mul] at r
  exact ((f.trans r).trans j.neg.symm).mono (by linarith)

theorem edge_observe (pp : p*p = 1) (h : Foil.LayerCap T δ p a)
    (m : Step η T T b u) (c : Slide T α b p false)
    (g : Square.Close β (L b (T-L p T)) (R z (T-L p T))) :
    Square.Close (170560*δ+4*η+2*α+2*β) (edge p a (L b T)) (R z (edge p a T)) := by
  have co : Square.Close α (L b (L p T)) (L p (L b T)) := by
    rw [← L_mul,← L_mul]
    exact c
  have v := (Square.Close.refl (L b T)).add co.neg
  rw [sub_L,sub_eq_add_neg] at g
  have l := edge_close p a (v.symm.trans g)
  rw [← sub_eq_add_neg,edge_sub,edge_right,edge_sub] at l
  have i := (Square.Close.refl (edge p a (L b T))).add (edge_move pp h m).neg
  have j := (Square.Close.refl (edge p a T)).add (edge_cap pp h).neg
  rw [neg_neg,← sub_eq_add_neg] at i
  rw [neg_neg,← sub_eq_add_neg] at j
  have w := (i.symm.trans l).trans (j.R z)
  rw [Twine.radd] at w
  exact doubled w (by linarith)

theorem edge_canonical (aa : a*a = 1) (m : Step η T T a u) (p : U d)
    (c : Slide T α b a false) :
    Square.Close (4*η+4*α) (R u (edge p a (L b T))) (-(edge p a (L b T))) := by
  have v := (Square.Close.L m b).symm
  rw [LR] at v
  have g : Square.Close α (L b (L a T)) (L a (L b T)) := by
    rw [← L_mul,← L_mul]; exact c
  have q := edge_close p a (v.trans g)
  rw [edge_right,edge_axis _ aa] at q
  exact q.mono (by linarith)

theorem edge_opposite (aa : a*a = 1) (m : Step η T T a u) (p : U d)
    (c : Slide T α b a true) :
    Square.Close (4*η+4*α) (R u (edge p a (L b T))) (edge p a (L b T)) := by
  have v := (Square.Close.L m b).symm
  rw [LR] at v
  have g : Square.Close α (L b (L a T)) (-(L a (L b T))) := by
    rw [← L_mul,← L_mul,← L_neg]; exact c
  have q := edge_close p a (v.trans g)
  rw [edge_right,edge_neg,edge_axis _ aa,neg_neg] at q
  exact q.mono (by linarith)

theorem edge_observe_axis (p : U d) (aa : a*a = 1) (c : Slide T α t a false)
    (g : Square.Close β (L t (T-L a T)) (R z (T-L a T))) :
    Square.Close (2*α+2*β) (edge p a (L t T)) (R z (edge p a T)) := by
  have co : Square.Close α (L t (L a T)) (L a (L t T)) := by
    rw [← L_mul,← L_mul]
    exact c
  have v := (Square.Close.refl (L t T)).add co.neg
  rw [sub_L,sub_eq_add_neg] at g
  have l := edge_close p a (v.symm.trans g)
  rw [← sub_eq_add_neg,edge_sub,edge_right,edge_sub,edge_axis _ aa,edge_axis _ aa,
    sub_neg_eq_add,sub_neg_eq_add,Twine.radd] at l
  exact doubled l (by linarith)

#print axioms edge_observe
#print axioms edge_opposite
end
end MIPStar.Connes.Phase3Wing.Nacre
