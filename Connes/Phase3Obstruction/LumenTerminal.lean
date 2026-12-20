import Connes.Phase3Obstruction.LumenScalar

/-! Read the tests directly on the final rotated matrix and use
the new focus weights in the terminal cut. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open Halo (shears move)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 860000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P : CMatrix d} {q z s u v : ℝ}

theorem project (hp : IsStarProjection P) (hx : 0 ≤ X) (hu : X ≤ 1)
    (he : Real.sqrt (Prism.energy B X) ≤ z) (hl : Real.sqrt (cost B.powers X) ≤ 24/5*u)
    (hf : Solar.Paid.first B n X ≤ v^2) (hq : 0 ≤ q) (ha : 0 ≤ u) (hb : 0 ≤ v)
    (joint : u^2+v^2 ≤ q^2)
    (test : extras B (rotateMap B.r X) ≤ (32*q)^2)
    (hs : 1000*z ≤ s) (hw : 5000*q ≤ s) (hm : hsNorm (P-X)+5*z ≤ s) :
    ∃ Q, IsStarProjection Q ∧ hsNorm (P-Q) ≤ 100*s ∧
      focus B Q ≤ (18/5*z+4750*q)*s ∧ Passed Q (800*q) (targetTest B) := by
  let Y := rotateMap B.r X
  have hy := (sound_rotate B.r).pos hx
  have hz := (Real.sqrt_nonneg _).trans he
  have t := (Credit.readChecks hx hu (show 0 ≤ 3*v by positivity) (Solar.Paid.readFirst hx hf).2.2).2
  have f : disp B.r Y ≤ 6*q := by
    have a := turn_fixed (B:=B) (X:=X) (e:=3*v) (fun i => t (.inl i)) hx.isSelfAdjoint
    change disp B.r Y ≤ _ at a
    have b : v ≤ q := le_of_sq_le_sq (by linarith only [joint,sq_nonneg u]) hq
    linarith only [a,b]
  have h : Real.sqrt (cost B.H X) ≤ 71/10*u := by
    have a := quadLamps B.sum_pow X
    rw [total_eq] at a
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [a,(Real.sqrt_le_iff.mp hl).2,sq_nonneg u]⟩
  have d' : hsNorm (P-Y) ≤ s :=
    (triangle P X Y).trans (by unfold Y; linarith only [hm,move he,hz])
  obtain ⟨r,hr,g⟩ := cut hp hy (shears he).1 f (Wind.lamp h hq ha hb joint hx.isSelfAdjoint t) hs hw d'
  refine ⟨_,matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian r,?_,g,?_⟩
  · rw [hsNorm_sub_comm] at d' ⊢
    exact (wideDistance hy.isSelfAdjoint.isHermitian hp (le_trans (by norm_num) hr.1)
      hr.2).trans (mul_le_mul_of_nonneg_left d' (by norm_num))
  · intro i
    have z := extras_bound B hy ((sound_rotate B.r).le_one hu) (by positivity) test
    have b : Pass Y (32*q) (targetTest B i) := z (.inr (.inr i))
    exact WeightedNear.mono (transfer hy hr.1 b) (by linarith)

#print axioms project
end MIPStar.Connes.Phase3Obstruction.Lumen

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Wind
open Prism (energy)
open Solar (rate)
open AltPort Crown Weighted Hinge FiveSharp Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m g : ℕ}

theorem terminal (h : State B n P Q r k e q (l+1))
    (hn : n = 15000) (xs : List ℕ)
    (ht : r ≤ 123 ∧ 1 ≤ q ∧ xs.length = k ∧ Solar.Wind.runs true k q (4*e) z xs = true ∧
       Solar.route k q (4*e) xs + 5*z ≤ b + 36*(4*e) ∧ 1000*z ≤ b ∧ xs ≠ [] ∧ b < g ∧
       4*(36*e)^2+15*g*b ≤ 15*g^2 ∧
       18*z*g+18*z*5000*q+5*4750*q*(36*e+b+5000*q) ≤ 5*f^2 ∧ 80000*q ≤ f ∧
       l+1 ≤ r ∧ 100*(36*e+b+5000*q) ≤ 2^(r-(l+1))) :
    ∃ R, IsStarProjection R ∧ hsNorm (P-R) ≤ Weighted.budget l (hsNorm P) ∧
      focus B R ≤ (f*Weighted.budget r (hsNorm P))^2 ∧ Passed R (1/100*(f*Weighted.budget r (hsNorm P))) (targetTest B) := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hnil,hbg,hg,hf,ht,hl,hm⟩ := ht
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
  obtain ⟨x,y,x₁,eq,sy,ey,ly,dy⟩ := stages (v:=v) xs (by omega) hv s (by ring) (by positivity) e₀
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
  let S := 36*(e:ℝ)*v+b*x+5000*(q*a)
  have d' : hsNorm (Q-Y)+5*(z*x) ≤ S := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at dy
    unfold S Y
    linarith only [dy,mul_le_mul_of_nonneg_right hb' x₀,qa]
  have z' : 1000*(z*x) ≤ S := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_right
      (show 1000*(z:ℝ) ≤ b by exact_mod_cast hz) x₀,show 0 ≤ (e:ℝ)*v by positivity,qa]
  have w' : 5000*((q:ℝ)*a) ≤ S := le_add_of_nonneg_left (by positivity)
  have hly := ly.resolve_left (fun f => hnil f.2)
  rw [show k-xs.length=0 by omega] at hly sy
  rw [show level 0*q=q by norm_num [level]] at hly
  rw [show rate 0 = 24/5 by simp [Solar.rate]] at hly
  have hLamp : Real.sqrt (cost B.powers Y) ≤ 24/5*(q*x) := by
    unfold Y
    linarith only [hly]
  let v' := Real.sqrt (Solar.Paid.first B n Y)
  have c₁ : Solar.Paid.first B n Y = v'^2 := (Real.sq_sqrt (Solar.Paid.firstPos B n hx)).symm
  have c₂ : 0 ≤ extras B (rotateMap B.r Y) := extras_pos B ((sound_rotate _).pos hx)
  have t := sy.cap
  rw [Paid.reserve,LinearMap.add_apply,Solar.Paid.reserve,Paid.auditEq,pow_zero,
      Module.End.one_apply,Nat.cast_zero,zero_mul,add_zero] at t
  change (q*y)^2 + (Solar.Paid.first B n Y + 1/1024*extras B (rotateMap B.r Y)) ≤ (q*a)^2 at t
  have d₁ : ((q:ℝ)*x)^2 + v'^2 ≤ (q*a)^2 := by
    linarith only [t,c₁,c₂,pow_le_pow_left₀ (show 0 ≤ (q:ℝ)*x by positivity)
      (mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg _)) 2]
  have d₂ : extras B (rotateMap B.r Y) ≤ (32*(q*a))^2 := by
    linarith only [t,c₁,sq_nonneg v',sq_nonneg (q*y)]
  obtain ⟨R,hp,hd,he,hw⟩ := Lumen.project h.proj hx hu ey hLamp c₁.le qa
    (by positivity) (Real.sqrt_nonneg _) d₁ d₂ z' w' d'
  refine ⟨R,hp,?_,he.trans (Lumen.scalar v₁ hy₀ hy sy.pos h₀ eq hbg hg hf),?_⟩
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ Weighted.budget (l+1) (hsNorm P) := by
      apply hd.trans
      have t := scalarBound ha hl hm
      push_cast at t
      unfold S
      change 100*(36*(e:ℝ)+b+5000*q)*a ≤ _ at t
      linarith only [t,mul_le_mul_of_nonneg_left v₁ (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left hy₀ (Nat.cast_nonneg (α:=ℝ) b)]
    exact (add_le_add h.near step).trans_eq (budget_double _ _)
  · intro i
    apply WeightedNear.mono (hw i)
    change _ ≤ 1/100*(f*a)
    linarith only [mul_le_mul_of_nonneg_right (show 80000*(q:ℝ) ≤ f by exact_mod_cast ht) h₀]

#print axioms terminal
end MIPStar.Connes.Phase3Obstruction.Lumen.Wind
