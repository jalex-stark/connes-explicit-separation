import Connes.Phase3Wing.Guide

/-! Retain the smaller charge of each individual comparison in the two opposite branches. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {p q r s0 : U d} {V : U k} {τ : ℝ}
theorem dual_add (g : Step η T T s0 V)
    (h : Slide T δ s0 q true) (t : Slide T τ s0 (q*p) false) :
    Square.Close (δ+η+(τ+η)) (L s0 (L q (T+L p T)))
      (R V (-(L q (T-L p T)))) := by
  have j := (show Square.Close τ (L (s0*(q*p)) T) (L (q*p*s0) T) from t).trans
    (show Square.Close η (L (q*p*s0) T) (R V (L (q*p) T)) by
      rw [L_mul (q*p) s0,← LR]; exact Square.Close.L g (q*p))
  have u := (show Square.Close δ (L (s0*q) T) (L (-(q*s0)) T) from h).trans
    (show Square.Close η (L (-(q*s0)) T) (-(R V (L q T))) by
      rw [L_neg,L_mul,← LR]; exact (Square.Close.L g q).neg)
  rw [add_L,add_L,sub_L,R,Matrix.neg_mul,Matrix.sub_mul,neg_sub,
    ← L_mul q p,← L_mul,← L_mul,sub_eq_add_neg,add_comm (_*V.val)]
  exact u.add j

theorem dual_sub (g : Step η T T s0 V)
    (h : Slide T δ s0 r false) (t : Slide T τ s0 (r*p) true) :
    Square.Close (δ+η+(τ+η)) (L s0 (L r (T+L p T))) (R V (L r (T-L p T))) := by
  have j := (show Square.Close τ (L (s0*(r*p)) T) (L (-(r*p*s0)) T) from t).trans
    (show Square.Close η (L (-(r*p*s0)) T) (-(R V (L (r*p) T))) by
      rw [L_neg,L_mul (r*p) s0,← LR]; exact (Square.Close.L g (r*p)).neg)
  have u := (show Square.Close δ (L (s0*r) T) (L (r*s0) T) from h).trans
    (show Square.Close η (L (r*s0) T) (R V (L r T)) by
      rw [L_mul,← LR]; exact Square.Close.L g r)
  rw [add_L,add_L,sub_L,R,Matrix.sub_mul,← L_mul r p,← L_mul,← L_mul,sub_eq_add_neg]
  exact u.add j

section
variable {p q r y : Pin w} {a b c : Fin w}

end

end
end MIPStar.Connes.Phase3Wing.Refine
