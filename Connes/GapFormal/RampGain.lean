import Connes.GapFormal.RampMeanMoments

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrated retained gain
for an arbitrary finite matrix law at the final exponent. -/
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

/-- The mean square minus the squared mean is noncommutative variance
in the integral following eq:scalederivative. -/
lemma spread_eq (d : Draw A) {X : A → Op ι} (a : ∀ i, 0 ≤ X i) (u : ℝ) :
    d.E (fun i => tr ((J (a i) u - meanCut d a u)^2)) =
    squareCut d a u - tr ((meanCut d a u)^2) :=
  mean_spread d (fun i => J (a i) u)

/-- The integrated penalty estimate of sec:scaleprice for any finite law.
Both occurrences of the matrix mean use the same law. The exponent t = 74/5
and the slope 1.23 are those of the final trial. -/
theorem scale_gain (d : Draw A) {X : A → Op ι} (a : ∀ i, 0 ≤ X i) :
    let G := bary d fun i => J (a i)
    let m := bary_path d (fun i => path_J (a i))
    let V := fun u => d.E fun i => tr ((J (a i) u - G u)^2)
    gain * d.E (fun i => tr ((X i)^2)) -
      (123/100)*(1-1/t)*(∫ u in (0:ℝ)..1, volumeWeight u * V u) ≤
    ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  let G := meanCut d a
  let V := fun u => d.E fun i => tr ((J (a i) u - G u)^2)
  let l := (gain-123/100)*(1-powerRatio)
  let r := (123/100)*(1-1/t)
  have m : Path G (bary d fun i => hard (a i)) := bary_path d (fun i => path_J (a i))
  have z := regular_bary d (fun i => regular_hard (a i))
  refine le_trans ?_ (secant_trace m z).2
  have cv : Continuous (fun u => volumeWeight u * V u) := by
    have b := continuous_tr (path_square m)
    simp only [tr_smul] at b
    simp only [V,G,spread_eq,mul_sub]
    exact (square_cont d a).sub b
  have eq (u) : volumeWeight u * (l*tr (G u) + r*squareCut d a u) =
      volumeWeight u * score (G u) + r * (volumeWeight u * V u) := by
    simp only [V,G,spread_eq,l,r,score]
    ring
  have k : l*(37/32) + r*(74/69) = gain := by
    unfold l r powerRatio Bill.t
    ring
  have s : (∫ u in (0:ℝ)..1, volumeWeight u * (l*tr (G u) + r*squareCut d a u)) =
      (l*(37/32) + r*(74/69)) * d.E (fun i => tr ((X i)^2)) :=
    mean_moments d a l r
  simp_rw [eq] at s
  rw [k,integral_add ((path_score m).intervalIntegrable 0 1)
    ((cv.intervalIntegrable 0 1).const_mul r),intervalIntegral.integral_const_mul] at s
  exact (sub_eq_of_eq_add s.symm).le

#print axioms scale_gain
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
