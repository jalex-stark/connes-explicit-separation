import Connes.GapFormal.RampPotentialSlope

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The formula for a
continuous penalty vanishing near zero and the decoder's retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open Channel.Fee

/-- The scalar hypotheses with the paper's explicit potential imply the two
integrability assertions and the equality in eq:scalederivative. -/
theorem cutoff_terms (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m (potentialSlope f)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope f) u) :=
  scale_terms m z (slope_cont c pos zero) (potential_integral c pos zero)
    (fun x _ => potential_equation pos zero x)

/-- The original trace identity with the explicit primitive of eq:scalederivative. -/
theorem cutoff_identity {G Z : ℝ → Op ι} (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * fc (m.pos u) (potentialSlope f))) :=
  (cutoff_terms m z c pos zero).2.2

/-- All four branches of the retained penalty agree at their adjacent knots
in the application of eq:scalederivative. -/
lemma retained_cont : Continuous (retained ∘ affine) := by
  have h : Continuous retained := by
    unfold retained
    refine Continuous.if_le continuous_const ?_ continuous_id' continuous_const ?_
    · refine Continuous.if_le (by unfold low; fun_prop) ?_ continuous_id' continuous_const ?_
      · refine Continuous.if_le (by unfold Penalty.mid; fun_prop)
          (by unfold high Penalty.mid; fun_prop) continuous_id' continuous_const ?_
        intro x hx
        subst x
        unfold high
        ring
      · intro x hx
        subst x
        rw [if_pos (by norm_num [keep])]
        norm_num [low,Penalty.mid]
    · intro x hx
      subst x
      rw [if_pos (by norm_num [sideFee,z,lam])]
      norm_num [low,sideFee,z,lam]
  exact h.comp (by unfold affine; fun_prop)

/-- One quarter is below the first knot in eq:scalederivative at the final parameters. -/
lemma retained_zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/4)) : (retained ∘ affine) x = 0 := by
  rw [Function.comp_apply,retained]
  apply if_pos
  norm_num [affine,β,sideFee,z,lam]
  linarith only [hx.2]

/-- The identity eq:scalederivative for the actual decoder penalty. -/
theorem retained_identity (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u)) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope (retained ∘ affine)) u) :=
  cutoff_identity m z retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero

#print axioms cutoff_identity
#print axioms retained_identity
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
