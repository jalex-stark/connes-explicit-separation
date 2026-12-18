module

public import Connes.Twine.Restrict

@[expose] public section
/-! Conjugation preserves the diagonal terms X and PXP and negates the
remaining terms PX and XP. Therefore a vanishing compression gives
the missing anticommutation. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k : ℕ} {T Y Z : Rect d k} {δ α β η : ℝ}
  {p q x b : U d} {v u : U k}

theorem eq_opp (h : Square.Close δ (Y+Z) (-(Y+Z))) :
    Square.Close (δ/2) Y (-Z) := by
  apply doubled (a := δ) _ (by linarith)
  rw [Square.Close] at h ⊢
  convert h using 2
  abel

theorem radd (v : U k) (X Y : Rect d k) : R v (X+Y) = R v X + R v Y :=
  Matrix.add_mul _ _ _

theorem lneg (x : U d) (X : Rect d k) : L x (-X) = -(L x X) :=
  Matrix.mul_neg _ _

theorem even (s : Slide T α b x false) (g : Step η T T b v) :
    Square.Close (α+η) (L b (L x T)) (R v (L x T)) := by
  rw [← L_mul]
  have h := Square.Close.L g x
  rw [← L_mul,LR] at h
  exact Square.Close.trans s h

theorem odd (s : Slide T α b x true) (g : Step η T T b v) :
    Square.Close (α+η) (L b (L x T)) (-(R v (L x T))) := by
  rw [← L_mul]
  have h := Square.Close.L g x
  rw [← L_mul,LR] at h
  have t := (show AtVec T α (b*x) (-(x*b)) from s)
  rw [AtVec,L_neg] at t
  exact t.trans h.neg

set_option maxHeartbeats 1800000 in
theorem anti (s : Slide T α b p true) (m : Slide T β b x false)
    (g : Step η T T b v) (h : Step η T T p u) {z : U k} (r : Step η T T x z)
    (a : Square.Close δ (L x (T+L p T)+L p (L x (T+L p T)))
      (-(L x (T+L p T)+L p (L x (T+L p T))))) :
    Slide T (δ+4*α+4*β+12*η) x p true := by
  have u := m.append s h
  have y := s.append m r
  have f := s.append u (r.comp h)
  have i := (even m g).add (even f g)
  rw [← add_L,← radd] at i
  have j := (odd u g).add (odd y g)
  rw [← add_L,← neg_add,← radd] at j
  let Y := L x T + L (p*(x*p)) T
  let Z := L (x*p) T + L (p*x) T
  have bt : Square.Close δ (Y+Z) (-(Y+Z)) := by
    rw [Square.Close] at a ⊢
    unfold Y Z
    simp only [add_L,L_mul] at a ⊢
    convert a using 2
    abel
  have c := eq_opp bt
  have t := c.L b
  rw [lneg] at t
  have e := ((i.symm.trans t).trans j.neg).R v⁻¹
  rw [neg_neg,← R_mul,← R_mul,mul_inv_cancel,R_one,R_one] at e
  have k := (show Square.Close _ Y Z from e).symm.trans c
  change Square.Close _ (L (x*p) T) (L (-(p*x)) T)
  rw [L_neg]
  exact (eq_opp k).mono (by
    have hn := (rectHSNorm_nonneg _ _).trans s
    have hm := (rectHSNorm_nonneg _ _).trans m
    have ha := (rectHSNorm_nonneg _ _).trans a
    have hg := (rectHSNorm_nonneg _ _).trans g
    linarith only [hn,hm,ha,hg])

#print axioms anti

end
end MIPStar.Connes.Twine
