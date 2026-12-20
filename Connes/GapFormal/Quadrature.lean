import Connes.Dinur.BridgeLift.Factor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Dinur/paper/power.tex, eq:res. Adapt the finite quadrature of
BridgeLift/Quadrature.lean to include x log x on exactly the same nodes. -/
noncomputable section
namespace MIPStar.GapFormal
open Set MeasureTheory Connes.Dinur.BridgeLift

/-- Compactified entropy integrand, including value zero at a zero eigenvalue (eq:res). -/
def fee (p x : ℝ) : ℝ := x * (x - 1) * rat p x

/-- Two base moments of the compactified resolvent, also used with image prices (eq:res). -/
def resolventKernel (b : Bool) (x u : ℝ) : ℝ :=
  2 * u * (if b then fee (u^2) x else rat (u^2) x * rat (u^2) x)

/-- The interpolated denominator is positive at interior quadrature nodes (eq:res). -/
private lemma denom_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u ^ 2) * x + u ^ 2 := by
  by_cases hz : u = 0
  · simpa [hz] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith [hu.1, hu.2]) hx.le)
    (sq_pos_of_ne_zero hz)

/-- Both compactified kernels are continuous at every positive spectral value (eq:res). -/
lemma resolventKernel_continuous (b : Bool) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (resolventKernel b x) (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun u => rat (u ^ 2) x) (Icc (0 : ℝ) 1) := by
    unfold rat
    exact ContinuousOn.inv₀ (by fun_prop) (fun _ hu => (denom_pos hx hu).ne')
  cases b
  · exact ContinuousOn.mul (by fun_prop) (hc.mul hc)
  · exact ContinuousOn.mul (by fun_prop) (continuousOn_const.mul hc)

/-- The squared resolvent integrates to the reciprocal eigenvalue (eq:res). -/
lemma square_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, resolventKernel false x u) = x⁻¹ := by
  let F : ℝ → ℝ := fun u => u ^ 2 / (((1 - u ^ 2) * x + u ^ 2) * x)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (resolventKernel false x u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hn := (denom_pos hx hu).ne'
    have hs := (hasDerivAt_id' u).pow 2
    have ht := ((((hs.const_sub 1).mul_const x).add hs).mul_const x)
    convert hs.div ht (mul_ne_zero hn hx.ne') using 1
    simp only [resolventKernel, Bool.false_eq_true, if_false, rat, Pi.pow_apply, Pi.add_apply]
    field_simp
    ring
  have hi := (resolventKernel_continuous false hx).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]

/-- The fee kernel integrates to the entropy contribution of one eigenvalue (eq:res). -/
lemma fee_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, resolventKernel true x u) = x * Real.log x := by
  let F : ℝ → ℝ := fun u => -x * Real.log ((1 - u^2)*x + u^2)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (resolventKernel true x u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hn := (denom_pos hx hu).ne'
    have hs := (hasDerivAt_id' u).pow 2
    have ht := ((hs.const_sub 1).mul_const x).add hs
    convert (ht.log hn).const_mul (-x) using 1
    simp only [resolventKernel, if_true, fee, rat, Pi.pow_apply, Pi.add_apply, div_eq_mul_inv]
    ring
  have hi := (resolventKernel_continuous true hx).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]

variable {κ : Type}

/-- One finite rule realizes the Gram factor and the entropy potential simultaneously (eq:res). -/
structure EntropyRule (s : κ → ℝ) extends Rule s where
  entropy : ∀ i, 0 ≤ s i → (∑ j, w j * fee (p j) (s i)) = s i * Real.log (s i)

/-- Exact quadrature for the two moments in eq:res. Zero eigenvalues incur no fee. -/
theorem entropy_rule [Fintype κ] (s : κ → ℝ) : Nonempty (EntropyRule s) := by
  classical
  let d : κ → ℝ := fun i => if 0 < s i then s i else 1
  have hp (i : κ) : 0 < d i := by unfold d; split <;> positivity
  let f : ℝ → Bool × κ → ℝ := fun u i => resolventKernel i.1 (d i.2) u
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr (fun i => resolventKernel_continuous i.1 (hp i.2))
  obtain ⟨n, w, x, hw, hx, hi⟩ := finite_integral f hc
  let p : Fin n → ℝ := fun j => if x j = 0 then 1 else x j ^ 2
  refine ⟨⟨⟨n, p, fun j => w j * (2 * x j), ?_, ?_, ?_⟩, ?_⟩⟩
  · intro j
    unfold p
    split
    · exact ⟨zero_lt_one, le_rfl⟩
    · rename_i hj
      exact ⟨sq_pos_of_ne_zero hj, by nlinarith [(hx j).1, (hx j).2]⟩
  · intro j
    exact mul_nonneg (hw j) (mul_nonneg (by norm_num) (hx j).1)
  · intro i hsi
    have hd : d i = s i := if_pos hsi
    refine Eq.trans ?_ ((hi (false,i)).trans ((square_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]
  · intro i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, fee]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (true,i)).trans ((fee_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]

#print axioms entropy_rule
end MIPStar.GapFormal
