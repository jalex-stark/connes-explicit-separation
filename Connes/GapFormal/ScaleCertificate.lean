import Connes.GapFormal.ScalePrimitive
import Connes.GapFormal.IntervalCoords

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. The quadratic
is subtracted inside the antiderivative. Its remainder is monotone. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Penalty
open Channel.Fee Bill
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-- The derivative polynomial is nonnegative on the unit interval (sec:scaleprice). -/
theorem slope_nn (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) :
    0 ≤ slopeP x := by
  simp only [slopeP]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (7/8)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the zero penalty branch (sec:scaleprice). -/
theorem lower0 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ (127/500)) :
    0 ≤ 0 - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,quadratic,gain,powerRatio,t]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (127/1000)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the lower quadratic branch (sec:scaleprice). -/
theorem lower1 (x : ℝ) (hl : (253/1000) ≤ x) (hr : x ≤ (99/200)) :
    0 ≤ low (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,quadratic,gain,powerRatio,t,affine,β,low,baseFee,sideFee,z,lam]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (187/500)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the middle cubic branch (sec:scaleprice). -/
theorem lower2 (x : ℝ) (hl : (247/500) ≤ x) (hr : x ≤ (939/1000)) :
    0 ≤ mid (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,quadratic,gain,powerRatio,t,affine,β,mid,baseFee,z]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (1433/2000)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the upper penalty branch (sec:scaleprice). -/
theorem lower3 (x : ℝ) (hl : (469/500) ≤ x) (hr : x ≤ 1) :
    0 ≤ high (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,quadratic,gain,powerRatio,t,affine,β,high,mid,baseFee,z,fee,keep,mult,θ]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (969/1000)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Exact degree thirteen subsolution on the entire spectral unit interval (eq:scalederivative). -/
theorem scale_certificate : Certificate prim slopeP := by
  refine ⟨prim_pair,slope_nn,?_⟩
  intro x hx hy
  rw [← sub_nonneg,retained]
  split
  next e =>
    apply lower0 x hx
    norm_num [affine,sideFee,z,lam,β] at e
    linarith
  next e =>
    push Not at e
    split
    next a =>
      apply lower1 x <;> norm_num [affine,sideFee,z,lam,β] at e a <;> linarith
    next a =>
      push Not at a
      split
      next b =>
        apply lower2 x <;> norm_num [affine,keep,β] at a b <;> linarith
      next b =>
        apply lower3 x _ hy
        norm_num [affine,keep,β] at b
        linarith

end MIPStar.GapFormal.ScalePrice.Grove.Penalty
