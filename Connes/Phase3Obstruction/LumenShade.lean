import Connes.Phase3Obstruction.LumenReserve

/-! Transport the expanded reserve through SolarShade. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen.Wind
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
end MIPStar.Connes.Phase3Obstruction.Lumen.Wind

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Wind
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

end MIPStar.Connes.Phase3Obstruction.Lumen.Wind

namespace MIPStar.Connes.Phase3Obstruction.Lumen.Wind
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

end MIPStar.Connes.Phase3Obstruction.Lumen.Wind
