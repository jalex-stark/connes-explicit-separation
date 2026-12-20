import Connes.GapFormal.RampPrice

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The affine comparison
under the trace at the original four-piece penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open intervalIntegral

/-- The sec:scaleprice score is the exact integrated trace of the target
affine test against the hard matrix. -/
lemma price_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (hardSide m priceSlope) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) =
      ∫ u in (0:ℝ)..1, hardSide m priceSlope u := by
  have p : Primitive pricePrimitive priceSlope := by
    have r := price_add Primitive.nil
    change Primitive (pricePrimitive + 0) (priceSlope + 0) at r
    simpa only [add_zero] using r
  have k : eulerTerm pricePrimitive priceSlope = Penalty.quadratic := by
    funext x
    change priceSlope x*x - powerRatio*pricePrimitive x = _
    rw [mul_comm (priceSlope x),price_equation]
  refine ⟨(poly_terms m z p).2,?_⟩
  simpa only [k,softSide,quad_trace] using poly_identity m z p

/-- Monotonicity under the trace requires only a positive hard matrix.
In particular, the two averages in eq:scalederivative need not commute. -/
lemma price_hard (m : Path G Z) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    hardSide m priceSlope u ≤ hardSide m (potentialSlope (retained ∘ affine)) u := by
  apply mul_le_mul_of_nonneg_left _ (weight_nn hu)
  refine HS.bound_right (fc_le (m.pos u) ?_) (m.hard u)
  intro i
  exact slope_price ⟨eig_nonneg (m.pos u) i,spectrum_upper (m.pos u) (m.le u hu.1) i⟩

/-- Apply the explicit identity and the three-piece secant comparison of
sec:scaleprice to both weighted integrals of the actual penalty. -/
theorem secant_trace (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) ≤
      ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  obtain ⟨i,k⟩ := price_trace m z
  obtain ⟨a,b,_⟩ := cutoff_terms m z retained_cont.continuousOn
    (by norm_num : (0:ℝ) < 1/4) retained_zero
  refine ⟨a,?_⟩
  rw [k,retained_identity m z]
  exact integral_mono_on zero_le_one i b (price_hard m)

#print axioms price_trace
#print axioms price_hard
#print axioms secant_trace
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
