import Connes.GapFormal.RetainedGain
import Connes.GapFormal.TraceResult

/-! Dinur/paper/costscaleprice.tex, scale primitive.
The rational coefficients below solve linear inequalities on the Bernstein coefficients.
The interval proofs recheck the inequalities by polynomial identities (sec:scaleprice). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Penalty
open Channel.Fee Bill

section
set_option maxHeartbeats 4000000
set_option maxRecDepth 2048

/-- Store the primitive together with its derivative, indexed by a single proof. -/
structure Pair where
  p : ℝ → ℝ
  q : ℝ → ℝ
  matches_slope : Primitive p q

/-- Insert a monomial and its derivative together, keeping the two polynomials in sync. -/
def candidate : Pair :=
  ⟨_,_,
    Primitive.cons 0 (8445451/10000000)
    (Primitive.cons 1 (-5873909/10000000)
    (Primitive.cons 2 (-2362027/5000000)
    (Primitive.cons 3 (32661427/10000000)
    (Primitive.cons 5 (-645829539/5000000)
    (Primitive.cons 6 (8087110103/10000000)
    (Primitive.cons 7 (-24825756179/10000000)
    (Primitive.cons 8 (44966413859/10000000)
    (Primitive.cons 9 (-2013077377/400000)
    (Primitive.cons 10 (34299451381/10000000)
    (Primitive.cons 11 (-13079363443/10000000)
    (Primitive.cons 12 (1071656833/5000000) Primitive.nil)))))))))))⟩

def prim := candidate.p
def slopeP := candidate.q

end

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. The quadratic
is subtracted inside the antiderivative. Its remainder is monotone (sec:scaleprice). -/
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-- The derivative polynomial is nonnegative on the unit interval. -/
theorem slope_nn (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ 1) :
    0 ≤ slopeP x := by
  simp only [slopeP,candidate]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (17/20)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the zero penalty branch. -/
theorem lower0 (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ (127/500)) :
    0 ≤ 0 - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,candidate,quadratic,gain,powerRatio,t]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (1/8)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the lower quadratic branch. -/
theorem lower1 (x : ℝ) (hl : (253/1000) ≤ x) (hr : x ≤ (99/200)) :
    0 ≤ low (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,candidate,quadratic,gain,powerRatio,t,affine,β,low,baseFee,sideFee,z,lam]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := intervalCoords hl hr (by norm_num)
  field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the middle cubic branch. -/
theorem lower2 (x : ℝ) (hl : (247/500) ≤ x) (hr : x ≤ (939/1000)) :
    0 ≤ mid (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,candidate,quadratic,gain,powerRatio,t,affine,β,mid,baseFee,z]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl|rfl⟩ := splitCoords (b := (3/4)) hl hr (by norm_num)
  all_goals field_simp; ring_nf; positivity

/-- Prove the primitive comparison throughout the upper penalty branch. -/
theorem lower3 (x : ℝ) (hl : (469/500) ≤ x) (hr : x ≤ 1) :
    0 ≤ high (affine x) - (x*slopeP x-powerRatio*prim x+quadratic x) := by
  simp only [slopeP,prim,candidate,quadratic,gain,powerRatio,t,affine,β,high,mid,baseFee,z,fee,keep,mult,θ]
  ring_nf
  obtain ⟨u,v,hu,hv,hs,rfl⟩ := intervalCoords hl hr (by norm_num)
  field_simp; ring_nf; positivity

/-- Exact degree thirteen subsolution on the entire spectral unit interval (eq:scalederivative). -/
theorem scale_certificate : Certificate prim slopeP := by
  refine ⟨candidate.matches_slope,slope_nn,?_⟩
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
