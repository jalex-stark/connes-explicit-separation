import Connes.GapFormal.Average
import Connes.GapFormal.Angles

/-! Dinur/paper/power.tex, lem:expose. Variance on a possibly singular pair law.
A completed square avoids constructing conditional projections in the quotient
by zero-weight cells. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
set_option maxHeartbeats 1000000

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {ρ : ℝ}

/-- Bound twice the centered covariance by the sum of marginal second moments times ρ
(lem:expose). -/
lemma cov_weak (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (f : X → ℝ) (g : Y → ℝ) (hf : avg G (fun x _ => f x) = 0)
    (hg : avg G (fun _ y => g y) = 0) :
    2 * avg G (fun x y => f x * g y) ≤
      ρ * (avg G (fun x _ => (f x)^2) + avg G (fun _ y => (g y)^2)) := by
  let a := avg G (fun x _ => f x ^ 2)
  let b := avg G (fun _ y => g y ^ 2)
  have ha : 0 ≤ a := avg_nn G fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := avg_nn G fun _ _ => sq_nonneg _
  have hm : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h := (le_abs_self _).trans (mc f g hf hg)
  dsimp [a, b] at hm
  linarith only [h, mul_le_mul_of_nonneg_left hm hr]

/-- Control the centered second moment by the two local approximation errors (lem:expose). -/
lemma centered_variance (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (hf : avg G (fun x _ => f x) = 0)
    (hg : avg G (fun _ y => g y) = 0) :
    (1-ρ)*avg G (fun x y => z x y ^ 2) ≤
      avg G (fun x y => (z x y - f x)^2) + avg G (fun x y => (z x y - g y)^2) := by
  have h := cov_weak mc hr f g hf hg
  have e : ∀ x y, (1+ρ)*((z x y - f x)^2 + (z x y - g y)^2 - (1-ρ)*z x y^2) =
      ((1+ρ)*z x y - f x - g y)^2 + (ρ*(f x^2 + g y^2) - 2*(f x*g y)) := by
    intro x y
    ring
  have he := congrArg (avg G) (funext fun x => funext (e x))
  rw [avg_scale, avg_sub, avg_add, avg_scale, avg_add, avg_sub, avg_scale, avg_scale,
    avg_add] at he
  have hn := avg_nn G (f := fun x y => ((1+ρ)*z x y - f x - g y)^2)
    fun _ _ => sq_nonneg _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+ρ by linarith)
  linarith only [h, he, hn]

/-- Distance to constants is controlled by the distances to any two local arrays (lem:expose). -/
theorem scalar_variance (ht : G.total ≠ 0) (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (1-ρ)*avg G (fun x y => (z x y - avg G z)^2) ≤
      avg G (fun x y => (z x y - f x)^2) + avg G (fun x y => (z x y - g y)^2) := by
  let u : X → Y → ℝ := fun x _ => f x
  let v : X → Y → ℝ := fun _ y => g y
  exact (centered_variance mc hr (fun x y => z x y - avg G z)
    (fun x => f x - avg G u) (fun y => g y - avg G v)
    (centered G ht u) (centered G ht v)).trans
    (add_le_add (center_difference G ht z u) (center_difference G ht z v))

variable {I : Type}

/-- The common vector for a branch. Real and imaginary coordinates use the same law (lem:expose). -/
def meanVec (G : Game X Y A B) (z : X → Y → I → ℂ) (i : I) : ℂ :=
  ⟨avg G (fun x y => (z x y i).re), avg G (fun x y => (z x y i).im)⟩

/-- The projection estimate in lem:expose extended to arbitrary finite complex arrays. -/
theorem variance [Fintype I] (ht : G.total ≠ 0) (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → I → ℂ) (u : X → I → ℂ) (v : Y → I → ℂ) :
    (1-ρ)*avg G (fun x y => BridgeJoin.sq (z x y - meanVec G z)) ≤
      avg G (fun x y => BridgeJoin.sq (z x y - u x)) +
      avg G (fun x y => BridgeJoin.sq (z x y - v y)) := by
  simp only [sq_coords, Pi.sub_apply, Complex.sub_re, Complex.sub_im, meanVec,
    avg_sum, avg_add, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_add, add_add_add_comm (avg _ _) (avg _ _) (avg _ _) (avg _ _)]
  exact add_le_add (scalar_variance ht mc hr (fun x y => (z x y i).re)
    (fun x => (u x i).re) (fun y => (v y i).re))
    (scalar_variance ht mc hr (fun x y => (z x y i).im)
    (fun x => (u x i).im) (fun y => (v y i).im))

#print axioms variance
end MIPStar.GapFormal
