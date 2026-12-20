import Connes.GapFormal.SlotFinite

/-! costfirst.tex. A private pass reduces the second moment of the conditional mean. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


open Real
variable [Fintype A] (μ : Draw A) (f g : A → ℝ)

/-- Cauchy–Schwarz for the absolute scalar pairing (sec:intermediate). -/
lemma scalar_cs :
    |μ.E (fun a => f a*g a)| ≤ √(μ.E fun a => (f a)^2)*√(μ.E fun a => (g a)^2) := by
  have k : |μ.E (fun a => f a*g a)| ≤ μ.E (fun a => |f a*g a|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (μ.pos _),Draw.E,le_refl]
  refine k.trans (μ.cs (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_)
  intro x
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs,abs_mul]

/-- Centering at the mean minimizes expected squared distance (sec:intermediate). -/
lemma cc (h : μ.E f = 0) (x : ℝ) :
    μ.E (fun i => (f i)^2) ≤ μ.E fun i => (f i-x)^2 := by
  simp only [sub_sq,Draw.add,Draw.sub,Draw.scale',Draw.scale,h,Draw.const]
  linarith only [sq_nonneg x]

/-- Control the shared component of a mean using a private branch (sec:intermediate). -/
lemma private_pass (k : A → ℝ) (p : ℝ) (h : μ.E (fun i => (g i)^2) = p)
    (w : ∀ i, g i*f i = f i-k i) :
    (μ.E f-μ.E k)^2 ≤ p*μ.E fun i => (f i)^2 := by
  have a := pow_le_pow_left₀ (abs_nonneg _) (scalar_cs μ g f) 2
  rw [← h]
  simpa only [sq_abs,w,Draw.sub,mul_pow,sq_sqrt (μ.nn (fun _ => sq_nonneg _))] using a

#print axioms scalar_cs
#print axioms private_pass
end MIPStar.GapFormal.ScalePrice.First.Slot
