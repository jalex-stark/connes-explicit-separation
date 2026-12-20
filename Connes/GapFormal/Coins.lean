import Connes.GapFormal.SecantWidths

/-! Dinur/paper/costrest.tex eq:inspect. Product coins with a weight at
one distinguished coordinate. The weights can depend on the complete
outcome. No independence of the corresponding answers is used. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Finset

/-- Boolean selection of the positions of a trial string (eq:inspect). -/
abbrev Mask (n : ℕ) := Fin n → Bool

namespace Coin
variable {n : ℕ}

/-- Product mass of a mask under any pair of weights at each coordinate (eq:inspect). -/
def mass (w : Fin n → Bool → ℝ) (b : Mask n) := ∏ i, w i (b i)

/-- The other factors in the product at a distinguished position (eq:inspect). -/
def rest (d : Fin n → ℝ) (i : Fin n) := ∏ j ∈ univ.erase i, d j

/-- Sum product weights by multiplying the two-point totals (eq:inspect). -/
theorem sum_mass (w : Fin n → Bool → ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true = d i) : ∑ b, mass w b = ∏ i, d i := by
  rw [show (∑ b, mass w b) = ∏ i, ∑ t, w i t from (Fintype.prod_sum w).symm]
  exact prod_congr rfl fun i _ => by rw [Fintype.sum_bool,add_comm,h]

/-- Evaluate a function of one marked coin while integrating the remaining positions
(eq:inspect). -/
theorem mark (w : Fin n → Bool → ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true = d i) (i : Fin n) (f : Bool → ℝ) :
    (∑ b, mass w b * f (b i)) = (w i false*f false+w i true*f true)*rest d i := by
  let v (j : Fin n) (t : Bool) := w j t * if j = i then f t else 1
  have e (b : Mask n) : mass w b * f (b i) = mass v b := by
    unfold mass v
    rw [prod_mul_distrib]
    simp
  simp_rw [e]
  rw [sum_mass v (d:=fun j => v j false + v j true) (fun _ => rfl),
    ← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [v]
  · apply prod_congr rfl
    intro j hj
    simp only [v,if_neg (mem_erase.mp hj).1,mul_one,h]

/-- Number of positive marks, with support bounded by n (eq:inspect). -/
def count (b : Mask n) := (univ.filter fun i => b i = true).card

/-- The number of marked positions never exceeds the string length (eq:inspect). -/
theorem count_le (b : Mask n) : count b ≤ n := by
  simpa only [Fintype.card_fin] using (univ.filter fun i => b i = true).card_le_univ

/-- Express the count as the sum of real indicator functions (eq:inspect). -/
theorem count_eq (b : Mask n) :
    (count b : ℝ) = ∑ i, if b i then (1:ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

/-- Distribute the generating variable over the marked coordinates (eq:inspect). -/
theorem generating (w : Fin n → Bool → ℝ) (q : ℝ) (b : Mask n) :
    mass w b * q^count b =
      mass (fun i t => w i t * if t then q else 1) b := by
  unfold mass count
  rw [prod_mul_distrib,← prod_filter,prod_const]

/-- Compute the count-weighted generating sum by marking one coordinate at a time (eq:inspect). -/
theorem derivative (w : Fin n → Bool → ℝ) (q : ℝ) {d : Fin n → ℝ}
    (h : ∀ i, w i false + w i true*q = d i) :
    (∑ b, mass w b * q^count b * count b) = ∑ i, w i true*q*rest d i := by
  let v (i : Fin n) (t : Bool) := w i t * if t then q else 1
  have e (i : Fin n) : v i false + v i true = d i := by simpa [v] using h i
  simp_rw [generating,count_eq,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [v,Bool.false_eq_true,if_false,if_true,mul_zero,mul_one,zero_add] using
    mark v e i (fun t => if t then 1 else 0)

#print axioms sum_mass
#print axioms mark
#print axioms derivative
end Coin
end MIPStar.GapFormal.ScalePrice
