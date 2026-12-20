import Connes.GapFormal.RampIdentity

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Consequences for
the second moment and for the precise signed test used by the game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open intervalIntegral

/-- The square instance of eq:scalederivative. The right side is the mixed
moment with the hard projection, scaled by 1/(1-1/t). -/
theorem scale_square (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr ((G u)^2)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * (74/69 * tr (Z u * G u))) := by
  have k : Primitive (fun x => (37/69) * x^2) ((74/69:ℝ) • (id : ℝ → ℝ)) := by
    have r := Primitive.cons 1 (37/69) Primitive.nil
    have h : ((74/69:ℝ) • (id : ℝ → ℝ)) = fun x => (37/69)*(↑(1+1:ℕ):ℝ)*x^1 := by
      funext x
      change 74/69*x = _
      norm_num
    rw [h]
    simp only [add_zero] at r
    exact r
  have h : eulerTerm (fun x => (37/69)*x^2) ((74/69:ℝ) • (id : ℝ → ℝ)) =
      (id : ℝ → ℝ)^2 := by
    funext x
    change (74/69*x)*x - powerRatio*(37/69*x^2) = x^2
    norm_num [powerRatio,Bill.t]
    ring
  have a := poly_identity m z k
  simp only [h,softSide,hardSide,map_pow,fc_id,map_smul,Matrix.mul_smul,tr_smul] at a
  exact a

/-- Use the integrated equality of eq:scalederivative for the certified primitive
and an arbitrary integrable weighted lower test. -/
theorem integrate_regular (m : Path G Z) (z : Regular Z) (φ : ℝ → ℝ)
    (c : IntervalIntegrable (fun u => volumeWeight u * φ u) MeasureTheory.volume 0 1)
    (r : ∀ u ∈ Ioo (0:ℝ) 1, φ u ≤ score (G u) - reward (m.pos u)) :
    (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 := by
  have k := scale_certificate
  have cp := (primitive_calculus k.poly).2.1.continuousOn (s := Icc (0:ℝ) 1)
  have e (x) (_ : x ∈ Icc (0:ℝ) 1) := primitive_integral k.poly x
  have h (x) (_ : x ∈ Icc (0:ℝ) 1) :
      eulerTerm prim slopeP x = x*slopeP x - powerRatio*prim x := by
    change slopeP x*x - powerRatio*prim x = _
    rw [mul_comm (slopeP x)]
  obtain ⟨li,vi,_⟩ := scale_terms m z cp e h
  have a : (∫ u in (0:ℝ)..1, softSide m (eulerTerm prim slopeP) u) =
      (∫ u in (0:ℝ)..1, hardSide m slopeP u) := scale_identity m z cp e h
  have b : (∫ u in (0:ℝ)..1, slope m.pos slopeP prim Z u) = 0 := by
    rw [slope_sub m,integral_sub vi li,a,sub_self]
  apply le_trans _ b.le
  have s : IntervalIntegrable (slope m.pos slopeP prim Z) MeasureTheory.volume 0 1 := by
    rw [slope_sub m]
    exact vi.sub li
  refine integral_mono_on_of_le_Ioo zero_le_one c s ?_
  intro u hu
  exact mul_le_mul_of_nonneg_left ((r u hu).trans
    (compare (m.pos u) k (m.le u hu.1.le) (m.hard u)))
    (weight_nn (Ioo_subset_Icc_self hu))

#print axioms scale_square
#print axioms integrate_regular
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
