import Connes.GapFormal.RampEulerError

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Integrated trace formula
at the exponent 74/5 for any continuous derivative of an anchored primitive. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open Filter
variable {A : Type} [Fintype A]

/-- Both first moments are integrable in eq:scalederivative, including the
weight on the soft side used for approximating the primitive. -/
lemma controls (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable
      (fun u => (1+powerRatio) * (volumeWeight u * tr (G u))) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (fun u => volumeWeight u * tr (Z u)) MeasureTheory.volume 0 1 := by
  have w := continuous_tr m.weighted
  simp only [tr_smul] at w
  have v := z (fun _ => 1) continuous_const
  simp only [Matrix.mul_one] at v
  exact ⟨(w.intervalIntegrable 0 1).const_mul _,v⟩

/-- Both integrals in eq:scalederivative exist and have the same value.
Uniform approximation applies to the derivative. Spectral order then controls
the trace errors by the two corresponding first moments. -/
theorem scale_terms (m : Path G Z) (z : Regular Z)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m q) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) = (∫ u in (0:ℝ)..1, hardSide m q u) := by
  choose p r k a using approximate_derivative c
  have t (i) := poly_terms m z (k i)
  obtain ⟨l,v⟩ := controls m z
  obtain ⟨li,lf⟩ := weighted_limit (fun i => (t i).1) l
    (fun i => soft_error m (euler_error (k i) c e h (a i)))
  obtain ⟨vi,vf⟩ := weighted_limit (fun i => (t i).2) v (fun i => hard_error m (a i))
  refine ⟨li,vi,tendsto_nhds_unique ?_ vf⟩
  exact lf.congr (fun i => poly_identity m z (k i))

/-- The scale identity of costscaleprice.tex, eq:scalederivative, with
s = ((1-u)/u)^5. The imposed relation on the primitive is the fundamental theorem
of calculus at zero. No relation between the two eigenbases is assumed. -/
theorem scale_identity {G Z : ℝ → Op ι} (m : Path G Z) (z : Regular Z)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * fc (m.pos u) q)) :=
  (scale_terms m z c e h).2.2

/-- The identity eq:scalederivative for any finite law of positive matrices, at the actual
soft and hard spectral cutoffs of those matrices. -/
theorem scale_average (d : Draw A) {X : A → Op ι} (a : ∀ i, 0 ≤ X i)
    {b q f : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x = x*q x - powerRatio*b x) :
    let m := bary_path d (fun i => path_J (a i))
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u *
      tr (bary d (fun i => hard (a i)) u * fc (m.pos u) q)) :=
  scale_identity (bary_path d fun i => path_J (a i))
    (regular_bary d fun i => regular_hard (a i)) c e h

#print axioms scale_terms
#print axioms scale_identity
#print axioms scale_average
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
