import Connes.GapFormal.LawMarginals

/-! PRODUCT_CODE.md §2. Centered covariance is divided by two. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable (G : Game X Y A B)

/-- Split the mixture expectation into its original and independent terms (PRODUCT_CODE.md §2). -/
lemma split (ht : G.total ≠ 0) (f : X → Y → ℝ) :
    avg (half G) f = (avg G f + ∑ x, ∑ y, row G x*col G y*f x y)/2 := by
  simp only [avg,rule G ht,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]

omit [Fintype A] [Fintype B] in
/-- Factor a separated observable under the product of the marginals (PRODUCT_CODE.md §2). -/
lemma product (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, ∑ y, row G x*col G y*(f x*g y)) = L G f * R G g := by
  rw [mean_l,mean_r,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- The maximal-correlation parameter is halved, even at correlation one (PRODUCT_CODE.md §2). -/
theorem correlation (h : Correlation G ρ) (ht : G.total ≠ 0) :
    Correlation (half G) (ρ/2) := by
  intro f g hf hg
  rw [left G ht] at hf
  rw [right G ht] at hg
  rw [split G ht,product,L,R,hf,zero_mul,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    left G ht (fun x => f x^2),right G ht (fun y => g y^2)]
  linarith only [h f g hf hg]

#print axioms split
#print axioms correlation
end MIPStar.GapFormal.Law
