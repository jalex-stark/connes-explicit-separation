import Connes.GapFormal.FactorsSample

/-! Dinur/paper/costexpose.tex, eq:nu. Independent coordinates dilute the
variance of the likelihood ratio on the fresh coordinate by exactly 1/m. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Independent hiding Sample
open Finset Function
set_option maxHeartbeats 800000

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] (G : Game X Y A B)

/-- Last-coordinate resampling on a single question pair (eq:nu). -/
lemma single (ht : G.total ≠ 0) (i : Fin n) (d : X → Y → ℝ) :
    expect (copies n G) (fun z => d (z i).1 (z i).2) = avg G d := by
  rw [← resample (copies n G) (fun _ => ht) i]
  simp only [update_self, expect_const (copies n G) (fun _ => ht)]

/-- Centered density changes at different positions have zero cross moment (eq:nu). -/
lemma off_diag (ht : G.total ≠ 0) (i j : Fin n) (h : j ≠ i)
    (d : X → Y → ℝ) (hd : avg G d = 0) :
    expect (copies n G) (fun z => d (z i).1 (z i).2 * d (z j).1 (z j).2) = 0 := by
  rw [← resample (copies n G) (fun _ => ht) i]
  have hz (z : Sample n X Y) :
      avg G (fun x y => d x y * d (z j).1 (z j).2) = 0 := by
    simp_rw [mul_comm (d _ _) (d (z j).1 (z j).2)]
    rw [avg_scale,hd,mul_zero]
  simp only [update_self, update_of_ne h, hz, expect_const (copies n G) (fun _ => ht)]

omit [Fintype A] [Fintype B] in
/-- Move a sum over selected indices through the product law (eq:nu). -/
lemma expect_finite {I : Type} (s : Finset I) (f : I → Sample n X Y → ℝ) :
    expect (copies n G) (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, expect (copies n G) (f i) := by
  simp only [Independent.expect, Finset.mul_sum]
  exact sum_comm

/-- The centered score of a set of coordinates (eq:nu). -/
def fluctuation (d : X → Y → ℝ) (s : Finset (Fin n)) (z : Sample n X Y) : ℝ :=
  ∑ i ∈ s, d (z i).1 (z i).2

/-- The fresh-position likelihood fluctuation has mean zero (eq:nu). -/
lemma zero_fluctuation (ht : G.total ≠ 0) (d : X → Y → ℝ)
    (hd : avg G d = 0) (s : Finset (Fin n)) :
    expect (copies n G) (fluctuation d s) = 0 := by
  unfold fluctuation
  simp_rw [expect_finite G s (fun i z => d (z i).1 (z i).2), single G ht, hd, sum_const_zero]

/-- Exact variance of the centered sum, valid for all inspected subsets (eq:nu). -/
theorem second_fluctuation (ht : G.total ≠ 0) (d : X → Y → ℝ)
    (hd : avg G d = 0) (s : Finset (Fin n)) :
    expect (copies n G) (fun z => fluctuation d s z ^ 2) =
      (s.card:ℝ) * avg G (fun x y => d x y ^ 2) := by
  let f (i j : Fin n) (z : Sample n X Y) := d (z i).1 (z i).2 * d (z j).1 (z j).2
  have he (z) : fluctuation d s z ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i j z := by
    simp only [fluctuation, sq, Finset.sum_mul, Finset.mul_sum, f]
    exact sum_comm
  simp_rw [he]
  rw [expect_finite G s (fun i z => ∑ j ∈ s, f i j z), ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [expect_finite G s (f i), sum_eq_single_of_mem i hi]
  · simpa only [← sq, f] using single G ht i (fun x y => d x y ^ 2)
  · exact fun j _ h => off_diag G ht i j h d hd

end MIPStar.GapFormal.Signal
