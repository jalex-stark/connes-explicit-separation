import Deprecated.Connes.Phase3Obstruction.ReserveSplit

/-!
Keep the initial scale v and the residual scale x separate in the
coarea estimate. If y² = x² + 15/16 v², then 72 v x ≤ 38 y².
This is the only contribution from the first travel term.
-/
namespace MIPStar.Connes.Phase3Obstruction.Separate
open Credit (State)
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

theorem shade (h : State B n P Q r k e q (l+1))
    (hn : n = 150000) (xs : List ℕ)
    (ht : r ≤ 165 ∧ 1 ≤ q ∧ xs.length+j = k ∧ Sharp.runs k q (4*e) z xs = true ∧
       Sharp.route k q (4*e) xs ≤ b + 72*(4*e) ∧ 1000*z ≤ b ∧ 1 ≤ m ∧ m < 99 ∧
       10020*z*(b+38*e) ≤ massNum m*f^2 ∧ 100*q^2 ≤ m*w^2 ∧
       l+1 ≤ r ∧ 100*(b+72*e) ≤ 2^(r-(l+1))) :
    ∃ R, State B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,h₁,h₂,hf,hw,hl,hm⟩ := ht
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hs : hsNorm Q ≤ 2*hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  obtain ⟨v,s,c⟩ := h.paid
  have v₀ := s.pos
  have e₀ : Real.sqrt (cost B.G Q) ≤ (↑(4*e:ℕ):ℝ)*(v/4) := by
    push_cast
    linarith only [c]
  obtain ⟨x,y,x₁,eq,sy,ey,dy⟩ := stages (v:=v) xs (by omega) hv s (by ring) (by positivity) e₀
    hn hr hq ha h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg) hs
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  have hy := sy.bound hx hq h₀
  have x₀ : 0 ≤ x := (show 0 ≤ v/4 by positivity).trans x₁
  have xy : x ≤ y := le_of_sq_le_sq (by linarith only [eq,sq_nonneg v]) sy.pos
  have hb' : (Sharp.route k q (4*e) xs : ℝ) ≤ b + 72*(4*(e:ℝ)) := by exact_mod_cast hb
  have dy' : hsNorm (Q - (Weighted.block B n ^ xs.length) Q) ≤ 72*e*v+b*x := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at dy
    linarith only [dy,mul_le_mul_of_nonneg_right hb' x₀]
  have hz' : 1000 * (z*x) ≤ 72*e*v+b*x := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 1000*(z:ℝ) ≤ b by exact_mod_cast hz) x₀,show 0 ≤ (e:ℝ)*v by positivity]
  obtain ⟨ha',hu,hp',hA⟩ := massEq h₁ h₂
  obtain ⟨R,hp,ho,hd,he⟩ := shadeCut _ h.proj hx ey hz' dy' ha' hu
  refine ⟨R,hp,⟨y,?_,Real.sqrt_le_iff.mpr ⟨?_,?_⟩⟩,?_⟩
  · rw [show k-xs.length=j by omega] at sy
    apply sy.transfer ho (by linarith only [ha']) (by linarith only [hu]) _ hx hq h₀
    have t : 100*(q:ℝ)^2 ≤ m*(w:ℝ)^2 := by exact_mod_cast hw
    linarith only [t]
  · exact mul_nonneg (by positivity) sy.pos
  · have t : 10020*(z:ℝ)*(b+38*e) ≤ massNum m*(f:ℝ)^2 := by exact_mod_cast hf
    rw [hA] at t
    have g : 72*v*x ≤ 38*y^2 := by
      linarith only [eq,sq_nonneg (19*x-18*v),sq_nonneg v]
    apply (mul_le_mul_iff_right₀ hp').mp
    apply he.trans
    change 501/1000 * (z*x) * (72*e*v+b*x) ≤ area (m/100)*(f*y)^2
    linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y),
      mul_le_mul_of_nonneg_left g (show 0 ≤ (z:ℝ)*e by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x₀ xy 2) (show 0 ≤ (z:ℝ)*b by positivity)]
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      have t := scalarBound ha hl hm
      push_cast at t
      have v₁ := s.bound h.proj.nonneg hq h₀
      linarith only [t,mul_le_mul_of_nonneg_left v₁ (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left (xy.trans hy) (Nat.cast_nonneg (α:=ℝ) b)]
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms shade
end MIPStar.Connes.Phase3Obstruction.Separate
