import Connes.GapFormal.ProductCode

/-! PRODUCT_CODE.md §4, correl.tex lem:correlated. A mixture of the joint law and
the product law with arbitrary mixing weight. Both components use the same test. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (r : Set.Icc (0:ℝ) 1)

/-- Keep the original test on the original support and accept outside it, as in
PRODUCT_CODE.md §4. The mixing coin is private. -/
def weighted : Game X Y A B where
  w x y := r.val*G.μ x y + (1-r.val)*(row G x*col G y)
  w_nonneg x y := add_nonneg (mul_nonneg r.2.1 (G.μ_nonneg x y))
    (mul_nonneg (sub_nonneg.mpr r.2.2) (mul_nonneg (row_pos G x) (col_pos G y)))
  V := (half G).V

/-- The three-fifths mixture of PRODUCT_CODE.md §4. -/
def threeFifths := weighted G ⟨3/5, by norm_num, by norm_num⟩

/-- The comparison of the original summaries works on both branches of PRODUCT_CODE.md §4. -/
theorem weighted_compare (h : Comparison G) : Comparison (weighted G r) :=
  compare G h

/-- The reweighted question law in PRODUCT_CODE.md §4 has total mass one. -/
lemma weighted_total (ht : G.total ≠ 0) : (weighted G r).total = 1 := by
  simp only [Game.total,weighted,sum_add_distrib,← mul_sum,col_sum G ht,mul_one]
  rw [G.sum_μ ht,row_sum G ht]
  ring

/-- Compute the exact normalized law of the mixture in PRODUCT_CODE.md §4. -/
lemma weighted_rule (ht : G.total ≠ 0) (x : X) (y : Y) :
    (weighted G r).μ x y = r.val*G.μ x y + (1-r.val)*(row G x*col G y) := by
  rw [Game.μ,weighted_total G r ht,div_one]
  rfl

/-- Decompose the expectation in PRODUCT_CODE.md §4 by its private coin. -/
lemma weighted_split (ht : G.total ≠ 0) (f : X → Y → ℝ) :
    avg (weighted G r) f = r.val*avg G f + (1-r.val)*∑ x, ∑ y, row G x*col G y*f x y := by
  simp only [avg,weighted_rule G r ht,add_mul,mul_assoc r.val,mul_assoc (1-r.val),
    sum_add_distrib,← mul_sum]

/-- The mixture in PRODUCT_CODE.md §4 preserves the left marginal. -/
lemma weighted_left (ht : G.total ≠ 0) (f : X → ℝ) :
    avg (weighted G r) (fun x _ => f x) = avg G (fun x _ => f x) := by
  have h := product G f (fun _ => 1)
  simp only [L,R,avg_const G ht,mul_one] at h
  rw [weighted_split G r ht,h]
  ring

/-- The mixture in PRODUCT_CODE.md §4 preserves the right marginal. -/
lemma weighted_right (ht : G.total ≠ 0) (g : Y → ℝ) :
    avg (weighted G r) (fun _ y => g y) = avg G (fun _ y => g y) := by
  have h := product G (fun _ => 1) g
  simp only [L,R,avg_const G ht,one_mul] at h
  rw [weighted_split G r ht,h]
  ring

/-- The independent part contributes zero centered covariance in lem:correlated. -/
theorem weighted_correlation {ρ : ℝ} (h : Correlation G ρ) (ht : G.total ≠ 0) :
    Correlation (weighted G r) (r.val*ρ) := by
  intro f g hf hg
  rw [weighted_left G r ht] at hf
  rw [weighted_right G r ht] at hg
  rw [weighted_split G r ht,product,L,R,hf,zero_mul,mul_zero,add_zero,abs_mul,
    abs_of_nonneg r.2.1,weighted_left G r ht (fun x => f x^2),
    weighted_right G r ht (fun y => g y^2)]
  exact (mul_le_mul_of_nonneg_left (h f g hf hg) r.2.1).trans_eq (by ring)

#print axioms weighted_compare
#print axioms weighted_rule
#print axioms weighted_left
#print axioms weighted_right
#print axioms weighted_correlation
end MIPStar.GapFormal.Law
