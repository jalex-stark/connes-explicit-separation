import Connes.GapFormal.LawMixture

/-! PRODUCT_CODE.md §2. The half-mixture preserves both marginal laws. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable (G : Game X Y A B)

omit [Fintype A] [Fintype B] in
/-- Compute the left mean using the row marginal (PRODUCT_CODE.md §2). -/
lemma mean_l (f : X → ℝ) : L G f = ∑ x, row G x*f x := by
  simp only [L,avg,row,sum_mul]

omit [Fintype A] [Fintype B] in
/-- Compute the right mean using the column marginal (PRODUCT_CODE.md §2). -/
lemma mean_r (g : Y → ℝ) : R G g = ∑ y, col G y*g y := by
  simp only [R,avg,col,sum_mul]
  rw [sum_comm]

/-- The mixture preserves every row mass (PRODUCT_CODE.md §2). -/
lemma row_half (ht : G.total ≠ 0) (x : X) : row (half G) x = row G x := by
  unfold row
  simp only [rule G ht,← sum_div,sum_add_distrib,← mul_sum,col_sum G ht,mul_one]
  unfold row
  ring

/-- The mixture preserves every column mass (PRODUCT_CODE.md §2). -/
lemma col_half (ht : G.total ≠ 0) (y : Y) : col (half G) y = col G y := by
  unfold col
  simp only [rule G ht,← sum_div,sum_add_distrib,← sum_mul,row_sum G ht,one_mul]
  unfold col
  ring

/-- Changing the law preserves the expectation of a left observable (PRODUCT_CODE.md §2). -/
lemma left (ht : G.total ≠ 0) (f : X → ℝ) :
    avg (half G) (fun x _ => f x) = avg G (fun x _ => f x) := by
  change L (half G) f = L G f
  rw [mean_l,mean_l]
  simp only [row_half G ht]

/-- Changing the law preserves the expectation of a right observable (PRODUCT_CODE.md §2). -/
lemma right (ht : G.total ≠ 0) (g : Y → ℝ) :
    avg (half G) (fun _ y => g y) = avg G (fun _ y => g y) := by
  change R (half G) g = R G g
  rw [mean_r,mean_r]
  simp only [col_half G ht]

#print axioms left
#print axioms right
end MIPStar.GapFormal.Law
