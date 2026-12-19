import Connes.Phase3Obstruction.PrismTransfer

/-!
Each cut returns a projection with an allowance for both the future
tests and the weighted energy. For the scalar distance estimate retain
the two coefficients until the end, then complete a square.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted Hinge Heat
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 14000
variable {d n r k e q l : ℕ} {B : Base d} {P Q : CMatrix d}

structure State (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  paid : ∃ v : ℝ, Brisk.Saved B n k q (budget r (hsNorm P)) v Q ∧
    Real.sqrt (energy B Q) ≤ e*v
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem lift (h : Brisk.State B n P Q r k (32*e) q l) :
    State B n P Q r k (46*e) q l := by
  obtain ⟨v,s,t⟩ := h.paid
  refine ⟨h.proj,⟨v,s,?_⟩,h.near⟩
  have p := s.pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  push_cast at t ⊢
  linarith only [(bound B Q).2,(Real.sqrt_le_iff.mp t).2,sq_nonneg ((e:ℝ)*v)]

theorem forget (h : State B n P Q r k e q l) : Brisk.State B n P Q r k e q l := by
  obtain ⟨v,s,t⟩ := h.paid
  exact ⟨h.proj,⟨v,s,(Real.sqrt_le_sqrt (bound B Q).1).trans t⟩,h.near⟩

theorem lastLamp {u z x : ℝ}
    (h : Real.sqrt (cost B.powers Q) ≤ 54*u*x)
    (hx : 0 ≤ x) (hz : 24000*u ≤ z) :
    Real.sqrt (cost B.H Q) ≤ z*x/300 := by
  have a := quadLamps B.sum_pow Q
  rw [total_eq] at a
  have f := Real.sqrt_le_iff.mp h
  have b : 80*u*x ≤ z*x/300 := by linarith only [mul_le_mul_of_nonneg_right hz hx]
  apply le_trans _ b
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith only [f.1],by linarith only [a,f.2,sq_nonneg (u*x)]⟩

theorem quadratic {z b g x y v : ℝ} (h : y^2 = x^2 + 15/16*v^2)
    (hb : b < g) (hg : 4*z^2+15*g*b ≤ 15*g^2) :
    x*(z*v+b*x) ≤ g*y^2 := by
  apply (mul_le_mul_iff_right₀ (show 0 < 4*(g-b) by linarith only [hb])).mp
  rw [h]
  linarith only [sq_nonneg (2*(g-b)*x-z*v),mul_le_mul_of_nonneg_right hg (sq_nonneg v)]

#print axioms lift
#print axioms lastLamp
#print axioms quadratic
end MIPStar.Connes.Phase3Obstruction.Prism
