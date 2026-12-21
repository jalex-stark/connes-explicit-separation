import Deprecated.Connes.Phase3Obstruction.SolarPath

/-! Adapt PrismTransfer, PrismState and ZephyrShade to the one-sided lamp price of DawnLamp. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar.Wind
open Prism (mass energy pos)
open AltPort Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
variable {d n j q w f m : ℕ} {B : Base d} {X Q : CMatrix d} {a c r s y : ℝ}

variable [NeZero d]

theorem transfer (b : Paid.Saved B n j q a y X)
    (hx : 0 ≤ X) (hc : 0 < mass c) (hq : 1 ≤ q) (hw : q ≤ w) (hf : 1 ≤ f)
    (ht : c * (q:ℝ)^2 ≤ mass c * w^2) (hz : 502/1000*r*s ≤ mass c*(f*y)^2)
    (he : mass c * (energy B Q * w^2 + Paid.reserve B n j Q * f^2) ≤
      502/1000*r*s*w^2 + c*Paid.reserve B n j X*f^2) :
    ∃ u, Paid.Saved B n j w a u Q ∧ Real.sqrt (energy B Q) ≤ f*u := by
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let u := Real.sqrt (energy B Q) / f
  have id : (f:ℝ)*u = Real.sqrt (energy B Q) := mul_div_cancel₀ _ hf'.ne'
  refine ⟨u,⟨div_nonneg (Real.sqrt_nonneg _) hf'.le,?_⟩,id.symm.le⟩
  apply Cape.rebalance b.cap (Paid.reservePos B n j hx) (Nat.cast_nonneg _) ht hq'
    (Nat.cast_le.mpr hw) hf' hc
  rw [id,Real.sq_sqrt (pos B Q)]
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) _)

#print axioms transfer
end MIPStar.Connes.Phase3Obstruction.Solar.Wind

namespace MIPStar.Connes.Phase3Obstruction.Solar.Wind
open Prism (energy bound)
open AltPort Crown Weighted Hinge Heat
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 14000
variable {d n r k e q l : ℕ} {B : Base d} {P Q : CMatrix d}

structure State (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  paid : ∃ v : ℝ, Paid.Saved B n k q (budget r (hsNorm P)) v Q ∧
    Real.sqrt (energy B Q) ≤ e*v
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem lift (h : Paid.State B n P Q r k (32*e) q l) :
    State B n P Q r k (46*e) q l := by
  obtain ⟨v,s,t⟩ := h.paid
  refine ⟨h.proj,⟨v,s,?_⟩,h.near⟩
  have p := s.pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  push_cast at t ⊢
  linarith only [(Prism.bound B Q).2,(Real.sqrt_le_iff.mp t).2,sq_nonneg ((e:ℝ)*v)]


end MIPStar.Connes.Phase3Obstruction.Solar.Wind

namespace MIPStar.Connes.Phase3Obstruction.Solar.Wind
open Prism (energy massCount massScale cut)
open AltPort Crown Weighted Hinge Heat FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m g : ℕ}

omit [NeZero d] in
theorem lastLamp {u z x : ℝ}
    (h : Real.sqrt (cost B.powers Q) ≤ 10*u*x)
    (hx : 0 ≤ x) (hz : 4800*u ≤ z) :
    Real.sqrt (cost B.H Q) ≤ z*x/300 := by
  have a := quadLamps B.sum_pow Q
  rw [total_eq] at a
  have f := Real.sqrt_le_iff.mp h
  have b : 16*u*x ≤ z*x/300 := by linarith only [mul_le_mul_of_nonneg_right hz hx]
  apply le_trans _ b
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith only [f.1],by linarith only [a,f.2,sq_nonneg (u*x)]⟩

theorem shade (h : State B n P Q r k e q (l+1))
    (hn : n = 15000) (xs : List ℕ)
    (ht : r ≤ 123 ∧ 1 ≤ q ∧ xs.length+j = k ∧ runs true k q (4*e) z xs = true ∧
       Solar.route k q (4*e) xs ≤ b + 36*(4*e) ∧ 1000*z ≤ b ∧ 1 ≤ m ∧ m ≤ 25 ∧
       xs ≠ [] ∧ 4800*(level j*q) ≤ z ∧ b < g ∧
       4*(36*e)^2+15*g*b ≤ 15*g^2 ∧ 1004000*z*g ≤ massCount m*f^2 ∧ 20000*m*q^2 ≤ massCount m*w^2 ∧
       q ≤ w ∧ 1 ≤ f ∧
       l+1 ≤ r ∧ 100*(b+36*e) ≤ 2^(r-(l+1))) :
    ∃ R, State B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,h₁,h₂,hnil,hpwr,hbg,hg,hf,hw,hqw,hf₀,hl,hm⟩ := ht
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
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
  have hb' : (Solar.route k q (4*e) xs : ℝ) ≤ b + 36*(4*(e:ℝ)) := by exact_mod_cast hb
  have dy' : hsNorm (Q - (Weighted.block B n ^ xs.length) Q) ≤ 36*e*v+b*x := by
    rw [Nat.cast_mul,Nat.cast_ofNat] at dy
    linarith only [dy,mul_le_mul_of_nonneg_right hb' x₀]
  have hz' : 1000 * (z*x) ≤ 36*e*v+b*x := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 1000*(z:ℝ) ≤ b by exact_mod_cast hz) x₀,show 0 ≤ (e:ℝ)*v by positivity]
  obtain ⟨ha',hu,hp',hA⟩ := massScale h₁ h₂
  have hly := ly.resolve_left (fun f => hnil f.2)
  rw [show k-xs.length=j by omega] at hly
  have hst : Solar.rate j ≤ 10 := by unfold Solar.rate; split <;> norm_num
  have ww := mul_le_mul_of_nonneg_right hst (show 0 ≤ (↑(level j*q):ℝ)*x by positivity)
  rw [← mul_assoc,← mul_assoc] at ww
  have hLamp := lastLamp (hly.trans ww) x₀ (show 4800*↑(level j*q) ≤ (z:ℝ) by exact_mod_cast hpwr)
  obtain ⟨R,hp,hd,he⟩ := cut h.proj hx ey hLamp hz' dy' ha' hu
    (Paid.reserve B n j) (fun _ hh => Paid.reservePos B n j hh) f w
  refine ⟨R,hp,?_,?_⟩
  · rw [show k-xs.length=j by omega] at sy
    apply transfer sy hx hp' hq hqw hf₀ _ _ he
    · have t : 20000*(m:ℝ)*q^2 ≤ massCount m*(w:ℝ)^2 := by exact_mod_cast hw
      rw [hA] at t
      linarith only [t]
    · have t : 1004000*(z:ℝ)*g ≤ massCount m*(f:ℝ)^2 := by exact_mod_cast hf
      rw [hA] at t
      have u := Prism.quadratic eq (show (b:ℝ) < g by exact_mod_cast hbg)
        (show 4*(36*(e:ℝ))^2+15*(g:ℝ)*b ≤ 15*(g:ℝ)^2 by exact_mod_cast hg)
      linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg y),
        mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) z)]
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
end MIPStar.Connes.Phase3Obstruction.Solar.Wind
