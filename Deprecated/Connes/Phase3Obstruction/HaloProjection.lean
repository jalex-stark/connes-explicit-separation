import Deprecated.Connes.Phase3Obstruction.HaloArea

/-!
The three displacements of interest have different scales. Keep the
weight 48 on the rotation until comparing the two long nested words.
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open AltPort Crown Weighted Hinge Heat Accel FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 860000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P : CMatrix d} {q z s : ℝ}

theorem project (hp : IsStarProjection P) (hx : 0 ≤ X) (hu : X ≤ 1)
    (he : Real.sqrt (Prism.energy B X) ≤ z) (hl : Real.sqrt (cost B.powers X) ≤ 54*q)
    (hf : Brisk.first B n X ≤ q^2) (hq : 0 ≤ q)
    (hs : 1000*z ≤ s) (hw : 100000*q ≤ s) (hm : hsNorm (P-X)+5*z ≤ s) :
    ∃ Q, IsStarProjection Q ∧ hsNorm (P-Q) ≤ 100*s ∧
      focus B Q ≤ (18/5*z+3250*q)*s ∧ Passed Q (30*q+90*z) (targetTest B) := by
  let Y := rotateMap B.r X
  have hy := (sound_rotate B.r).pos hx
  have hz := (Real.sqrt_nonneg _).trans he
  have t := (Credit.readChecks hx hu (show 0 ≤ 3*q by positivity) (Brisk.readFirst hx hf).2.2).2
  have f : disp B.r Y ≤ 6*q := by
    have a := turn_fixed (B:=B) (X:=X) (e:=3*q) (fun i => t (.inl i)) hx.isSelfAdjoint
    change disp B.r Y ≤ _ at a
    linarith only [a]
  have h : Real.sqrt (cost B.H X) ≤ 80*q := by
    have a := quadLamps B.sum_pow X
    rw [total_eq] at a
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [a,(Real.sqrt_le_iff.mp hl).2,sq_nonneg q]⟩
  have d' : hsNorm (P-Y) ≤ s :=
    (triangle P X Y).trans (by unfold Y; linarith only [hm,move he,hz])
  obtain ⟨r,hr,g⟩ := cut hp hy (shears he).1 f (lamp h hq hx.isSelfAdjoint t) hs hw d'
  refine ⟨_,matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian r,?_,g,?_⟩
  · rw [hsNorm_sub_comm] at d' ⊢
    exact (wideDistance hy.isSelfAdjoint.isHermitian hp (le_trans (by norm_num) hr.1)
      hr.2).trans (mul_le_mul_of_nonneg_left d' (by norm_num))
  · intro i
    have b : Pass X (3*q) (targetTest B i) := t (.inr (.inr i))
    exact WeightedNear.mono (transfer hy hr.1 (replace b)) (by linarith only [move he])

#print axioms project
end MIPStar.Connes.Phase3Obstruction.Halo
