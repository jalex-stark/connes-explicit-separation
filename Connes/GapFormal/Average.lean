import Connes.GapFormal.Games

/-! Dinur/paper/power.tex, lem:expose. Expectations and centering over the question law. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset

variable {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Expectation preserves addition on a question pair (lem:expose). -/
lemma avg_add (f g : X → Y → ℝ) :
    avg G (fun x y => f x y + g x y) = avg G f + avg G g := by
  simp only [avg, mul_add, sum_add_distrib]

/-- Expectation preserves subtraction on a question pair (lem:expose). -/
lemma avg_sub (f g : X → Y → ℝ) :
    avg G (fun x y => f x y - g x y) = avg G f - avg G g := by
  simp only [avg, mul_sub, sum_sub_distrib]

/-- Move a constant multiplier outside the question average (lem:expose). -/
lemma avg_scale (r : ℝ) (f : X → Y → ℝ) :
    avg G (fun x y => r * f x y) = r * avg G f := by
  simp only [avg, Finset.mul_sum, mul_left_comm r]

/-- A normalized question law preserves constant payoffs (lem:expose). -/
lemma avg_const [Fintype A] [Fintype B] (ht : G.total ≠ 0) (r : ℝ) : avg G (fun _ _ => r) = r := by
  simp only [avg, ← Finset.sum_mul, G.sum_μ ht, one_mul]

/-- Interchange a finite sum with the question average (lem:expose). -/
lemma avg_sum {I : Type} [Fintype I] (f : X → Y → I → ℝ) :
    avg G (fun x y => ∑ i, f x y i) = ∑ i, avg G (fun x y => f x y i) := by
  simp only [avg, Finset.mul_sum]
  rw [sum_comm (f := fun i x => ∑ y, G.μ x y * f x y i)]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype A] [Fintype B]

/-- Pointwise payoff bounds pass to expectations (lem:expose). -/
lemma avg_mono {f g : X → Y → ℝ} (h : ∀ x y, f x y ≤ g x y) : avg G f ≤ avg G g :=
  sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h x y) (G.μ_nonneg x y)

/-- The average of a nonnegative payoff is nonnegative (lem:expose). -/
lemma avg_nn {f : X → Y → ℝ} (h : ∀ x y, 0 ≤ f x y) : 0 ≤ avg G f :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (G.μ_nonneg x y) (h x y)

/-- Subtracting the expectation gives a centered payoff (lem:expose). -/
lemma centered (ht : G.total ≠ 0) (f : X → Y → ℝ) :
    avg G (fun x y => f x y - avg G f) = 0 := by
  rw [avg_sub, avg_const G ht, sub_self]

/-- Expand the second moment of a centered payoff (lem:expose). -/
lemma center_sq (ht : G.total ≠ 0) (f : X → Y → ℝ) :
    avg G (fun x y => (f x y - avg G f)^2) =
      avg G (fun x y => f x y ^ 2) - avg G f ^ 2 := by
  simp_rw [show ∀ t : ℝ, (t - avg G f)^2 = t^2 - (2*avg G f)*t + avg G f^2 by
    intro t; ring]
  rw [avg_add, avg_sub, avg_scale, avg_const G ht]
  ring

/-- Centering contracts the mean square distance between two payoffs (lem:expose). -/
lemma center_difference (ht : G.total ≠ 0) (z u : X → Y → ℝ) :
    avg G (fun x y => (z x y - avg G z - (u x y - avg G u))^2) ≤
      avg G (fun x y => (z x y - u x y)^2) := by
  have h := center_sq G ht (fun x y => z x y - u x y)
  rw [avg_sub] at h
  simp_rw [show ∀ x y, z x y - avg G z - (u x y - avg G u) =
    z x y - u x y - (avg G z - avg G u) by intros; ring]
  rw [h]
  exact sub_le_self _ (sq_nonneg _)

omit [Fintype A] [Fintype B] in
/-- Independent normalized weights have maximal correlation zero (lem:expose). -/
theorem correlation_product (p : X → ℝ) (q : Y → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (h : ∀ x y, G.μ x y = p x * q y) : Correlation G 0 := by
  intro f g hf hg
  have he : avg G (fun x y => f x * g y) =
      (∑ x, p x * f x) * (∑ y, q y * g y) := by
    simp only [avg,h,Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    ring
  simp only [avg,h,mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,hq,one_mul] at hf
  simp only [avg,h,mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,hp,one_mul] at hg
  rw [he, hf, hg]
  simp

#print axioms correlation_product
end MIPStar.GapFormal
