import Connes.GapFormal.RampGain

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Two exact moments of
the mean hard projection and its product with the soft complement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open intervalIntegral
variable {A : Type} [Fintype A]

/-- The linear case of eq:scalederivative determines the integral of the hard trace. -/
lemma scale_linear (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u)) =
      (1-powerRatio)*(∫ u in (0:ℝ)..1, volumeWeight u * tr (G u)) := by
  have c : ContinuousOn (1 : ℝ → ℝ) (Icc (0:ℝ) 1) := continuousOn_const
  have e (x) (_ : x ∈ Icc (0:ℝ) 1) :
      id x = ∫ _ in (0:ℝ)..x, (1:ℝ) := by simp
  have h (x) (_ : x ∈ Icc (0:ℝ) 1) :
      ((1-powerRatio) • (id : ℝ → ℝ)) x = x*1 - powerRatio*id x := by
    change (1-powerRatio)*x = x*1 - powerRatio*x
    ring
  have b := scale_identity m z c e h
  simp only [map_smul,fc_id,tr_smul,map_one,Matrix.mul_one,
    mul_left_comm (volumeWeight _) (1-powerRatio),
    intervalIntegral.integral_const_mul] at b
  exact b.symm

/-- The two hard projection identities immediately following eq:scalederivative.
The variance uses the same finite law as each of the matrix averages. -/
theorem hard_moments (d : Draw A) {X : A → Op ι} (a : ∀ i, 0 ≤ X i) :
    let G := bary d fun i => J (a i)
    let Z := bary d fun i => hard (a i)
    let V := fun u => d.E fun i => tr ((J (a i) u - G u)^2)
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u)) = d.E (fun i => tr ((X i)^2)) ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * (1 - G u))) =
      (1-1/t)*(∫ u in (0:ℝ)..1, volumeWeight u * V u) := by
  let G := meanCut d a
  let Z := bary d fun i => hard (a i)
  have m : Path G Z := bary_path d (fun i => path_J (a i))
  have z : Regular Z := regular_bary d (fun i => regular_hard (a i))
  have l := mean_moments d a 1 0
  have r := mean_moments d a 0 1
  simp only [one_mul,zero_mul,add_zero,zero_add] at l r
  have h : (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u)) = d.E (fun i => tr ((X i)^2)) := by
    rw [scale_linear m z]
    change (1-powerRatio)*(∫ u in (0:ℝ)..1, volumeWeight u * tr (meanCut d a u)) = _
    rw [l,← mul_assoc,show (1-powerRatio)*(37/32) = 1 by norm_num [powerRatio,t],one_mul]
  refine ⟨h,?_⟩
  have b := scale_square m z
  simp_rw [mul_left_comm (volumeWeight _) (74/69:ℝ),
    intervalIntegral.integral_const_mul] at b
  have c := continuous_tr (path_square m)
  simp only [tr_smul] at c
  change (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * (1 - G u))) =
    (1-1/t)*(∫ u in (0:ℝ)..1, volumeWeight u * d.E (fun i => tr ((J (a i) u - meanCut d a u)^2)))
  simp_rw [Matrix.mul_sub,Matrix.mul_one,tr_sub,spread_eq,mul_sub]
  rw [integral_sub (controls m z).2 (z G m.cont),h,
    integral_sub ((square_cont d a).intervalIntegrable 0 1) (c.intervalIntegrable 0 1),r]
  unfold t
  linarith only [b]

#print axioms scale_linear
#print axioms hard_moments
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
