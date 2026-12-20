import Connes.Dinur.CutoffSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! From affine upper bounds on the derivative on the smooth pieces
to the scalar inequality used under the trace. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
open Set
noncomputable section
set_option maxHeartbeats 2200000

def Ceiling (v : ℝ → ℝ) (l r a b : ℝ) : Prop :=
  ∀ z ∈ Ioo l r, ∃ d : ℝ, HasDerivAt v d z ∧ d ≤ a + b*z

theorem interval {v : ℝ → ℝ} (cont : ContinuousOn v (Icc 0 1))
    {l r a b x : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (h : Ceiling v l r a b) (lo : l ≤ x) (hi : x ≤ r) :
    v r - v x ≤ a*(r-x)+b/2*(r*r-x*x) := by
  let Q (z : ℝ) := a*z + b/2*z*z
  have hd (z : ℝ) : HasDerivAt Q (a+b*z) z := by
    have t := hasDerivAt_id' z
    have eq : a*1 + (b/2*1*z + b/2*z*1) = a+b*z := by ring
    rw [← eq]
    exact (t.const_mul a).add ((t.const_mul (b/2)).mul t)
  have hm : AntitoneOn (fun z => v z - Q z) (Icc l r) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r)
    · exact (cont.mono (Icc_subset_Icc hl hr)).sub
        (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).continuousOn
    · rw [interior_Icc]
      intro z hz
      obtain ⟨_,hz',_⟩ := h z hz
      exact (hz'.sub (hd z)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      obtain ⟨d,hz',hp⟩ := h z hz
      change deriv (v - Q) z ≤ 0
      rw [(hz'.sub (hd z)).deriv]
      exact sub_nonpos.mpr hp
  have out : v r-Q r ≤ v x-Q x :=
    hm (show x ∈ Icc l r from ⟨lo,hi⟩) ⟨lo.trans hi,le_rfl⟩ hi
  unfold Q at out
  linarith only [out]

/-- The scalar comparison for both cutoff applications.
The inputs are the three derivative upper bounds on the support portion
above one half, continuity and positivity, and the one-point gain. -/
theorem secant {v : ℝ → ℝ} {γ : ℝ}
    (cont : ContinuousOn v (Icc 0 1)) (pos : ∀ z ∈ Icc 0 1, 0 ≤ v z)
    (gain : γ ≤ v 1) (small : γ ≤ 0.39)
    (first : Ceiling v (1/2) (4/5) price 0)
    (second : Ceiling v (4/5) (1-w) (height-rising*(1-w)) rising)
    (third : Ceiling v (1-w) 1 (height+falling*(1-w)) (-falling))
    {u : ℝ} (hu : u ∈ Icc 0 1) : γ-price*(1-u) ≤ v u := by
  have bw : (4:ℝ)/5 ≤ 1-w := by norm_num [w]
  have uw : 1-w ≤ 1 := by norm_num [w]
  have u0 : 0 ≤ 1-w := by norm_num [w]
  have endPart (x : ℝ) (a : 1-w ≤ x) (b : x ≤ 1) :
      v 1-v x ≤ (height-falling*(w-(1-x)/2))*(1-x) := by
    linarith only [interval cont u0 le_rfl third a b]
  have midPart (x : ℝ) (a : 4/5 ≤ x) (b : x ≤ 1-w) :
      v 1-v x ≤ price*(1-x) := by
    refine le_trans ?_ (middleBound (1-x))
    unfold middle
    linarith only [interval cont (by norm_num) uw second a b, endPart (1-w) le_rfl uw]
  rcases le_total u (1/2) with a|a
  · unfold price
    linarith only [pos u hu,a,small]
  rcases le_total u (4/5) with b|b
  · linarith only [gain,interval cont (by norm_num) (by norm_num) first a b,
        midPart (4/5) le_rfl bw]
  rcases le_total u (1-w) with c|c
  · linarith only [gain,midPart u b c]
  apply lower hu.2 gain
  rw [charge,if_pos (by linarith only [c] : 1-u ≤ w)]
  exact endPart u c hu.2

#print axioms interval
#print axioms secant

end
end MIPStar.Connes.Dinur.CutoffSlope
