import Connes.Phase3Obstruction.LumenArea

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

end MIPStar.Connes.Phase3Obstruction.Lumen.Wind
