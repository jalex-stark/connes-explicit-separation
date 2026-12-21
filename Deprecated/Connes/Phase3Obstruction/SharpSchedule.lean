import Deprecated.Connes.Phase3Obstruction.SharpPath

/-! Retain the same scaled energy at every coarea recut. Both
distance and energy have the scale of the accumulated allowance,
so the square root after a cut also scales by that amount. -/
namespace MIPStar.Connes.Phase3Obstruction.Sharp
open Credit (State)
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 910000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {D X P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ} {a s t : ℝ}

theorem shade (h : State B n P Q r k e q (l+1))
    (hn : n = 150000) (xs : List ℕ)
    (ht : r ≤ 165 ∧ 1 ≤ q ∧ xs.length+j = k ∧ runs k q e z xs = true ∧
       b = route k q e xs ∧ 1000*z ≤ b ∧ 1 ≤ m ∧ m < 99 ∧
       10020*z*b ≤ massNum m*f^2 ∧ 100*q^2 ≤ m*w^2 ∧
       l+1 ≤ r ∧ 100*b ≤ 2^(r-(l+1))) :
    ∃ R, State B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,h₁,h₂,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hs : hsNorm Q ≤ 2*hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  obtain ⟨v,s,c⟩ := h.paid
  obtain ⟨y,_,sy,ey,dy⟩ := stages xs (by omega) hv s c hn hr hq ha h.proj.nonneg
    (sub_nonneg.mp h.proj.one_sub_nonneg) hs
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  have hy := sy.bound hx hq h₀
  let b := route k q e xs
  have hz' : 1000 * (z*y) ≤ b*y := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) sy.pos
  obtain ⟨ha',hu,hp',hA⟩ := massEq h₁ h₂
  obtain ⟨R,hp,ho,hd,he⟩ := shadeCut _ h.proj hx ey hz' dy ha' hu
  refine ⟨R,hp,⟨y,?_,Real.sqrt_le_iff.mpr ⟨?_,?_⟩⟩,?_⟩
  · rw [show k-xs.length=j by omega] at sy
    apply sy.transfer ho (by linarith only [ha']) (by linarith only [hu]) _ hx hq h₀
    have t : 100*(q:ℝ)^2 ≤ m*(w:ℝ)^2 := by exact_mod_cast hw
    linarith only [t]
  · exact mul_nonneg (by positivity) sy.pos
  · have t : 10020*(z:ℝ)*b ≤ massNum m*(f:ℝ)^2 := by exact_mod_cast hf
    rw [hA] at t
    apply (mul_le_mul_iff_right₀ hp').mp
    apply he.trans
    change 501/1000 * (z*y) * (b*y) ≤ area (m/100)*(f*y)^2
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y)]
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      have t := scalarBound ha hl hm
      push_cast at t
      exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans t
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms shade
end MIPStar.Connes.Phase3Obstruction.Sharp
