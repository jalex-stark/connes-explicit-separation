import Connes.Dinur.BridgeLift.Convex
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The substitution p = u² gives a continuous vector of moments vanishing at the left endpoint.
Its exact finite quadrature therefore uses only strictly positive resolvent parameters. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeLift
open Set MeasureTheory

/-- Scalar resolvent in compactified coordinates. -/
def rat (p x : ℝ) : ℝ := ((1 - p) * x + p)⁻¹

private def kernel (x u : ℝ) : ℝ :=
  2 * u * (rat (u ^ 2) x * rat (u ^ 2) x)

private lemma denom_pos {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u ^ 2) * x + u ^ 2 := by
  by_cases hz : u = 0
  · simpa [hz] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith [hu.1, hu.2]) hx.le)
    (sq_pos_of_ne_zero hz)

private lemma kernel_continuous {x : ℝ} (hx : 0 < x) :
    ContinuousOn (kernel x) (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun u => rat (u ^ 2) x) (Icc (0 : ℝ) 1) := by
    unfold rat
    exact ContinuousOn.inv₀ (by fun_prop) (fun _ hu => (denom_pos hx hu).ne')
  exact ContinuousOn.mul (by fun_prop) (hc.mul hc)

private lemma kernel_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in (0 : ℝ)..1, kernel x u) = x⁻¹ := by
  let F : ℝ → ℝ := fun u => u ^ 2 / (((1 - u ^ 2) * x + u ^ 2) * x)
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (kernel x u) u := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have hn := (denom_pos hx hu).ne'
    have hs := (hasDerivAt_id' u).pow 2
    have ht := ((((hs.const_sub 1).mul_const x).add hs).mul_const x)
    convert hs.div ht (mul_ne_zero hn hx.ne') using 1
    unfold kernel rat
    simp only [Pi.pow_apply, Pi.add_apply]
    field_simp
    ring
  have hi := (kernel_continuous hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F]

variable {κ : Type}

/-- Exact simultaneous second moments for all positive members of a finite list. -/
structure Rule (s : κ → ℝ) where
  n : ℕ
  p : Fin n → ℝ
  w : Fin n → ℝ
  node : ∀ j, p j ∈ Ioc (0 : ℝ) 1
  weight : ∀ j, 0 ≤ w j
  moment : ∀ i, 0 < s i →
    (∑ j, w j * (rat (p j) (s i) * rat (p j) (s i))) = (s i)⁻¹

theorem quadrature [Fintype κ] (s : κ → ℝ) : Nonempty (Rule s) := by
  classical
  let d : κ → ℝ := fun i => if 0 < s i then s i else 1
  have hp (i : κ) : 0 < d i := by unfold d; split <;> positivity
  let f : ℝ → κ → ℝ := fun u i => kernel (d i) u
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr (fun i => kernel_continuous (hp i))
  obtain ⟨n, w, x, hw, hx, hi⟩ := finite_integral f hc
  let p : Fin n → ℝ := fun j => if x j = 0 then 1 else x j ^ 2
  refine ⟨⟨n, p, fun j => w j * (2 * x j), ?_, ?_, ?_⟩⟩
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
    refine Eq.trans ?_ ((hi i).trans ((kernel_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, kernel]
    · simp [p, hj, f, hd, kernel, mul_assoc]

namespace Rule
variable {s : κ → ℝ} (Q : Rule s)

lemma square (i : κ) (hi : 0 ≤ s i) :
    (∑ j, Q.w j * ((s i * rat (Q.p j) (s i)) * (s i * rat (Q.p j) (s i)))) = s i := by
  rcases hi.eq_or_lt with h | h
  · simp [← h]
  calc
    _ = (∑ j, Q.w j * (rat (Q.p j) (s i) * rat (Q.p j) (s i))) * (s i * s i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Q.moment i h, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

lemma price (i : κ) (hi : 0 ≤ s i) :
    (∑ j, Q.w j * (rat (Q.p j) (s i) * (s i - s i * s i) * rat (Q.p j) (s i)))
      ≤ 1 - s i := by
  rcases hi.eq_or_lt with h | h
  · simp [← h]
  apply le_of_eq
  calc
    _ = (∑ j, Q.w j * (rat (Q.p j) (s i) * rat (Q.p j) (s i))) * (s i - s i * s i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [Q.moment i h]; field_simp

end Rule

#print axioms quadrature
#print axioms Rule.square
#print axioms Rule.price
end MIPStar.Connes.Dinur.BridgeLift
