module

public import Connes.Cross.Sound

@[expose] public section
/-! Recovering a product from one restricted branch. A joint comparison gives
an operator W fixing the positive P subspace. An X which anticommutes with W
therefore has zero compression to that subspace. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ α β η : ℝ}
  {p q r w x b : U d} {v u : U k}

theorem switch (h : Slide T δ p q true) : Slide T δ q p true := by
  have t := (show AtVec T δ (p*q) (-(q*p)) from h).symm.neg
  rwa [neg_neg] at t

def Fixed (T : Rect d k) (δ : ℝ) (p w : U d) :=
  Square.Close δ (T+L p T) (L w (T+L p T))

theorem fixed_of_branch (h : Square.Close δ (L q (T+L p T)) (L r (T+L p T)))
    (s : q*q = 1) : Fixed T δ p (q*r) := by
  have v := h.L q
  rw [← L_mul,s,L_one] at v
  rw [Fixed,L_mul]
  exact v

theorem fixed_right (h : Fixed T δ p w) (e : Slide T α p w false)
    (m : Step η T T x v) :
    Square.Close (δ+α+4*η) (L x T+L p (L x T)) (L w (L x T)+L p (L w (L x T))) := by
  have z := (show Square.Close δ (T+L p T) (L w (T+L p T)) from h)
  rw [add_L] at z
  have t := (show AtVec T α (p*w) (w*p) from e).symm
  rw [AtVec,L_mul,L_mul] at t
  have l := (z.trans ((Square.Close.refl _).add t)).R v
  have a := (show Square.Close η (L x T) (R v T) from m)
  have c := a.L w
  rw [LR] at c
  have j := a.add (a.L p)
  have g := c.add (c.L p)
  rw [LR,← show ∀ X Y : Rect d k, R v (X+Y) = R v X + R v Y from
    fun _ _ => Matrix.add_mul _ _ _] at j g
  exact ((j.trans l).trans g.symm).mono (by linarith)

theorem reverse_fix (h : Fixed T δ p w) (s : Slide T α w x true)
    (m : Step η T T p v) :
    Square.Close (α+(α+2*η)+δ) (L w (L x (T+L p T))) (-(L x (T+L p T))) := by
  have a := (show AtVec T α (w*x) (-(x*w)) from s)
  have b := a.right m
  rw [AtVec,L_mul,L_neg,L_mul] at a
  rw [AtVec,L_mul,L_mul,L_mul,L_neg,L_mul] at b
  have j := a.add b
  rw [← neg_add] at j
  simp only [← add_L] at j
  exact j.trans (Square.Close.L h x).neg.symm

set_option maxHeartbeats 1800000 in
theorem compression (h : Fixed T δ p w) (s : Slide T α w x true)
    (e : Slide T β p w false) (m : Step η T T p v) (g : Step η T T x u) :
    let Y := L x (T+L p T)
    Square.Close (4*δ+4*α+2*β+16*η) (Y+L p Y) (-(Y+L p Y)) := by
  have a := fixed_right h e g
  have t := fixed_right h e (g.comp m)
  rw [L_mul x p] at t
  have c := reverse_fix h s m
  have z := c.add (c.L p)
  rw [show ∀ X : Rect d k, L p (-X) = -(L p X) from
    fun _ => Matrix.mul_neg _ _,← neg_add] at z
  have f := a.add t
  rw [add_add_add_comm (L x _),add_add_add_comm (L w _)] at f
  simp only [add_L] at z ⊢
  exact (f.trans z).mono (by linarith)

#print axioms compression

end
end MIPStar.Connes.Twine
