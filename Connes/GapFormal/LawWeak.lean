import Connes.GapFormal.CorrelatedProduct
import Mathlib.Algebra.QuadraticDiscriminant

/-! correl.tex, sec:correl. A scalar criterion for maximal correlation. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}


/-- Homogeneous one-sided estimate, convenient when adding independent contributions
(sec:correl). -/
def Weak (G : Game X Y A B) (ρ : ℝ) : Prop :=
  ∀ (f : X → ℝ) (g : Y → ℝ), avg G (fun x _ => f x) = 0 →
    avg G (fun _ y => g y) = 0 →
    2 * avg G (fun x y => f x * g y) ≤
      ρ * (avg G (fun x _ => f x ^ 2) + avg G (fun _ y => g y ^ 2))

/-- Recover the geometric mean by scaling the first observable. The discriminant argument also
covers either second moment equal to zero (sec:correl). -/
theorem strong (hr : 0 ≤ ρ) (h : Weak G ρ) : Correlation G ρ := by
  intro f g hf hg
  let a := avg G (fun x _ => f x^2)
  let b := avg G (fun _ y => g y^2)
  let d := avg G (fun x y => f x*g y)
  have ha : 0 ≤ a := avg_nn G fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := avg_nn G fun _ _ => sq_nonneg _
  have p (t : ℝ) : 0 ≤ (ρ*a)*(t*t) + (-2*d)*t + ρ*b := by
    have k := h (fun x => t*f x) g (by rw [avg_scale,hf,mul_zero]) hg
    simp only [mul_assoc,mul_pow,avg_scale] at k
    change 2*(t*d) ≤ ρ*(t^2*a+b) at k
    linarith only [k]
  have z := discrim_le_zero p
  unfold discrim at z
  change |d| ≤ ρ*Real.sqrt a*Real.sqrt b
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  linarith only [z]

/-- Every normalized law has maximal correlation at most one (sec:correl). -/
theorem unit (G : Game X Y A B) : Correlation G 1 := by
  apply strong zero_le_one
  intro f g _ _
  rw [one_mul,← avg_scale,← avg_add]
  exact avg_mono G fun x y => by nlinarith only [sq_nonneg (f x - g y)]

#print axioms strong
#print axioms unit
end MIPStar.GapFormal.Law
