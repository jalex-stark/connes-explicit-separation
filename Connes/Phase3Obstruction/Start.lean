import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames

/-!
A joint allowance for the two charges in the first cut. The selection
argument specializes the layer formulas used by Weighted.pick. The
allowances here need only sum to less than the total mass.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge Matrix MeasureTheory
open Set (Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {ι : Type} [Fintype ι] {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}

/-- Share the normalized mass between movement and one positive linear functional. -/
theorem jointPick (h : IsHermitian D) (hd : hsNorm D = 1)
    (U : ι → UnitaryMatrix d) {r : ℝ} (hu : ∀ i, disp (U i) D ≤ r)
    (F : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ X, 0 ≤ X → 0 ≤ F X)
    {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hjoint : Fintype.card ι * (2*r) / x^2 + F (D^2) / q^2 < 1) :
    ∃ P : CMatrix d, IsStarProjection P ∧ 0 < hsNorm P ∧
      (∀ i, disp (U i) P ≤ x*hsNorm P) ∧ F P ≤ (q*hsNorm P)^2 := by
  obtain ⟨ia,ha⟩ := mass_layer h
  obtain ⟨ib,hb⟩ := surface_layer h hd U hu
  obtain ⟨ic,hc⟩ := layer F h
  let S := matrixSquareSpectralCut D
  let b (s : ℝ) := surface U (S s) / x^2
  let c (s : ℝ) := F (S s) / q^2
  have ib' : IntegrableOn b (Ioi (0:ℝ)) := ib.div_const _
  have ic' : IntegrableOn c (Ioi (0:ℝ)) := ic.div_const _
  have ex : ∃ s : ℝ, b s + c s < hsNorm (S s)^2 := by
    by_contra! he
    have hi := integral_mono ia (ib'.add ic') he
    simp only [Pi.add_apply] at hi
    rw [ha,hd,one_pow, integral_add ib' ic'] at hi
    unfold b c S at hi
    rw [integral_div,integral_div,hc] at hi
    exact hjoint.not_ge (hi.trans (add_le_add_left
      (div_le_div_of_nonneg_right hb (sq_nonneg x)) _))
  obtain ⟨s,hs⟩ := ex
  have hs' : IsStarProjection (S s) := matrixSquareSpectralCut_isStarProjection h s
  have pb : 0 ≤ b s := div_nonneg (surface_nonneg _ _) (sq_nonneg _)
  have pc : 0 ≤ c s := div_nonneg (hp _ hs'.nonneg) (sq_nonneg _)
  have hnz : 0 < hsNorm (S s) := by
    apply (hsNorm_nonneg _).lt_of_ne
    intro e
    rw [← e] at hs
    linarith only [pb,pc,hs]
  refine ⟨S s,hs',hnz,?_,?_⟩
  · intro i
    apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg hx.le hnz.le)).mp
    rw [mul_pow, mul_comm]
    exact (surface_single U _ i).trans ((div_le_iff₀ (sq_pos_of_pos hx)).mp
      (show b s ≤ hsNorm (S s)^2 by linarith only [hs,pc]))
  · rw [mul_pow,mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hq)).mp
      (show c s ≤ hsNorm (S s)^2 by linarith only [hs,pb])

#print axioms jointPick
end MIPStar.Connes.Phase3Obstruction
