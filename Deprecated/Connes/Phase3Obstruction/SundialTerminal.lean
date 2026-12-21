import Deprecated.Connes.Phase3Obstruction.SundialScalar

/-! Adapt RayProjection and ZephyrTerminal to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Solar.Wind
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open Halo (shears move replace)
open Ray (focus Good cube)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 860000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P : CMatrix d} {q z s : ℝ}

theorem project (hp : IsStarProjection P) (hx : 0 ≤ X) (hu : X ≤ 1)
    (he : Real.sqrt (Prism.energy B X) ≤ z) (hl : Real.sqrt (cost B.powers X) ≤ 24/5*q)
    (hf : Solar.Paid.first B n X ≤ q^2) (hq : 0 ≤ q)
    (hs : 1000*z ≤ s) (hw : 100000*q ≤ s) (hm : hsNorm (P-X)+5*z ≤ s) :
    ∃ Q, IsStarProjection Q ∧ hsNorm (P-Q) ≤ 100*s ∧
      focus B Q ≤ (20/5*z+12300*q)*s ∧ Passed Q (15*q+45*z) (targetTest B) ∧
      WeightedNear Q (15*q) (B.r^3) 1 := by
  let Y := rotateMap B.r X
  have hy := (sound_rotate B.r).pos hx
  have hz := (Real.sqrt_nonneg _).trans he
  have t := (Credit.readChecks hx hu (show 0 ≤ 3*q by positivity) (Solar.Paid.readFirst hx hf).2.2).2
  have f : disp B.r Y ≤ 6*q := by
    have a := turn_fixed (B:=B) (X:=X) (e:=3*q) (fun i => t (.inl i)) hx.isSelfAdjoint
    change disp B.r Y ≤ _ at a
    linarith only [a]
  have h : Real.sqrt (cost B.H X) ≤ 71/10*q := by
    have a := quadLamps B.sum_pow X
    rw [total_eq] at a
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [a,(Real.sqrt_le_iff.mp hl).2,sq_nonneg q]⟩
  have d' : hsNorm (P-Y) ≤ s :=
    (triangle P X Y).trans (by unfold Y; linarith only [hm,move he,hz])
  obtain ⟨r,hr,g⟩ := cut hp hy (shears he).1 f (Solar.Wind.lamp h hq hx.isSelfAdjoint t) hs hw d'
  refine ⟨_,matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian r,?_,g,?_,?_⟩
  · rw [hsNorm_sub_comm] at d' ⊢
    exact (wideDistance hy.isSelfAdjoint.isHermitian hp (le_trans (by norm_num) hr.1)
      hr.2).trans (mul_le_mul_of_nonneg_left d' (by norm_num))
  · intro i
    have b : Pass X (3*q) (targetTest B i) := t (.inr (.inr i))
    exact WeightedNear.mono (transfer hy hr.1 (replace b)) (by linarith only [move he])

  · have a : WeightedNear X (3*q) (B.r^3) 1 := t (.inr (.inr 3))
    exact WeightedNear.mono (transfer hy hr.1 (Ray.cube B.r a)) (by linarith)

#print axioms project
end MIPStar.Connes.Phase3Obstruction.Sundial

namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Prism (energy)
open Ray (focus Good)
open Solar (rate)
open Solar.Wind
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m g : ℕ}

theorem terminal (h : Solar.Wind.State B n P Q r k e q (l+1))
    (hn : n = 15000) (xs : List ℕ)
    (ht : r ≤ 123 ∧ 1 ≤ q ∧ xs.length = k ∧ Solar.Wind.runs true k q (4*e) z xs = true ∧
       Solar.route k q (4*e) xs + 5*z ≤ b + 36*(4*e) ∧ 1000*z ≤ b ∧ xs ≠ [] ∧ b < g ∧
       4*(36*e)^2+15*g*b ≤ 15*g^2 ∧
       20*z*g+20*z*100000*q+5*12300*q*(36*e+b+100000*q) ≤ 5*f^2 ∧ 8*(15*q+45*z) ≤ 3*f ∧ 1000*q ≤ f ∧
       l+1 ≤ r ∧ 100*(36*e+b+100000*q) ≤ 2^(r-(l+1))) :
    ∃ R, IsStarProjection R ∧ hsNorm (P-R) ≤ Weighted.budget l (hsNorm P) ∧
      focus B R ≤ (f*Weighted.budget r (hsNorm P))^2 ∧ Good B R (3/8*(f*Weighted.budget r (hsNorm P))) := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hnil,hbg,hg,hf,ht,hc,hl,hm⟩ := ht
  have ha := hsNorm_nonneg P
  let a := Weighted.budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hs : hsNorm Q ≤ 2*hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  obtain ⟨v,s,c⟩ := h.paid
  have v₀ := s.pos
  have e₀ : Real.sqrt (energy B Q) ≤ (↑(4*e:ℕ):ℝ)*(v/4) := by
    push_cast
    linarith only [c]
  obtain ⟨x,y,x₁,eq,sy,ey,ly,dy⟩ := Solar.Wind.stages (v:=v) xs (by omega) hv s (by ring) (by positivity) e₀
    (.inl rfl) hn hr hq ha h.proj.nonneg (sub_nonneg.mp h.proj.one_sub_nonneg) hs
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  have hy := sy.bound hx hq h₀
  have x₀ : 0 ≤ x := (show 0 ≤ v/4 by positivity).trans x₁
  have xy : x ≤ y := le_of_sq_le_sq (by linarith only [eq,sq_nonneg v]) sy.pos
  let Y := (Weighted.block B n ^ xs.length) Q
  have hu : Y ≤ 1 := ((sound_block B n).pow xs.length).le_one (sub_nonneg.mp h.proj.one_sub_nonneg)
  have hb' : (Solar.route k q (4*e) xs : ℝ)+5*z ≤ b + 36*(4*(e:ℝ)) := by exact_mod_cast hb
  have hy₀ : x ≤ a := xy.trans hy
  have v₁ : v ≤ a := s.bound h.proj.nonneg hq h₀
  have qa : 0 ≤ (q:ℝ)*a := by positivity
  let S := 36*(e:ℝ)*v+b*x+100000*(q*a)
  have d' : hsNorm (Q-Y)+5*(z*x) ≤ S := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at dy
    unfold S Y
    linarith only [dy,mul_le_mul_of_nonneg_right hb' x₀,qa]
  have z' : 1000*(z*x) ≤ S := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_right
      (show 1000*(z:ℝ) ≤ b by exact_mod_cast hz) x₀,show 0 ≤ (e:ℝ)*v by positivity,qa]
  have w' : 100000*((q:ℝ)*a) ≤ S := le_add_of_nonneg_left (by positivity)
  have hly := ly.resolve_left (fun f => hnil f.2)
  rw [show k-xs.length=0 by omega] at hly sy
  rw [show level 0*q=q by norm_num [level]] at hly
  rw [show rate 0 = 24/5 by simp [Solar.rate]] at hly
  have hLamp : Real.sqrt (cost B.powers Y) ≤ 24/5*(q*a) := by
    unfold Y
    linarith only [hly,mul_le_mul_of_nonneg_left hy₀ (Nat.cast_nonneg (α:=ℝ) q)]
  have hFirst : Solar.Paid.first B n Y ≤ (q*a)^2 := by
    have h := sy.cap
    rw [Solar.Paid.reserve,Nat.cast_zero,zero_mul,add_zero] at h
    change (q*y)^2 + Solar.Paid.first B n Y ≤ (q*a)^2 at h
    linarith only [h,sq_nonneg (q*y)]
  obtain ⟨R,hp,hd,he,hw,hw₁⟩ := project h.proj hx hu ey hLamp hFirst qa z' w' d'
  refine ⟨R,hp,?_,he.trans (scalar v₁ hy₀ hy sy.pos h₀ eq hbg hg hf),⟨?_,?_⟩⟩
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ Weighted.budget (l+1) (hsNorm P) := by
      apply hd.trans
      have t := scalarBound ha hl hm
      push_cast at t
      unfold S
      change 100*(36*(e:ℝ)+b+100000*q)*a ≤ _ at t
      linarith only [t,mul_le_mul_of_nonneg_left v₁ (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left hy₀ (Nat.cast_nonneg (α:=ℝ) b)]
    exact (add_le_add h.near step).trans_eq (budget_double _ _)
  · intro i
    apply WeightedNear.mono (hw i)
    change _ ≤ 3/8*(f*a)
    linarith only [mul_le_mul_of_nonneg_right
      (show 8*(15*(q:ℝ)+45*z) ≤ 3*f by exact_mod_cast ht) h₀,
      mul_le_mul_of_nonneg_left hy₀ (Nat.cast_nonneg (α:=ℝ) z)]

  · apply hw₁.mono
    change _ ≤ 3/8*(f*a)/25
    linarith only [mul_le_mul_of_nonneg_right (show 1000*(q:ℝ) ≤ f by exact_mod_cast hc) h₀]

#print axioms terminal
end MIPStar.Connes.Phase3Obstruction.Sundial
