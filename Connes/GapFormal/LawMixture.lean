import Connes.GapFormal.FactorsCorrelation

/-! PRODUCT_CODE.md §2. Equal mixture with the product of the marginals. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable (G : Game X Y A B)

/-- Alice's marginal (PRODUCT_CODE.md §2). -/
def row (x : X) := ∑ y, G.μ x y
/-- Bob's marginal (PRODUCT_CODE.md §2). -/
def col (y : Y) := ∑ x, G.μ x y

/-- The row marginal has total mass one (PRODUCT_CODE.md §2). -/
lemma row_sum (ht : G.total ≠ 0) : ∑ x, row G x = 1 := G.sum_μ ht

/-- The column marginal has total mass one (PRODUCT_CODE.md §2). -/
lemma col_sum (ht : G.total ≠ 0) : ∑ y, col G y = 1 :=
  (sum_comm (f:=fun y x => G.μ x y)).trans (G.sum_μ ht)

/-- Each row mass is nonnegative (PRODUCT_CODE.md §2). -/
lemma row_pos (x : X) : 0 ≤ row G x := sum_nonneg fun y _ => G.μ_nonneg x y

/-- Each column mass is nonnegative (PRODUCT_CODE.md §2). -/
lemma col_pos (y : Y) : 0 ≤ col G y := sum_nonneg fun x _ => G.μ_nonneg x y

/-- On every pair in the original support the test is unchanged, even on an independent draw. Off
support every answer is accepted (PRODUCT_CODE.md §2). -/
def half : Game X Y A B where
  w x y := (G.μ x y + row G x * col G y)/2
  w_nonneg x y := div_nonneg
    (add_nonneg (G.μ_nonneg x y) (mul_nonneg (row_pos G x) (col_pos G y))) (by norm_num)
  V x y a b := if G.μ x y = 0 then true else G.V x y a b

/-- The equal mixture has total weight one (PRODUCT_CODE.md §2). -/
lemma total_half (ht : G.total ≠ 0) : (half G).total = 1 := by
  simp only [Game.total,half,← sum_div,sum_add_distrib,← mul_sum,col_sum G ht,mul_one]
  rw [G.sum_μ ht,row_sum G ht]
  norm_num

/-- Identify the normalized law with the average of the original and product laws
(PRODUCT_CODE.md §2). -/
lemma rule (ht : G.total ≠ 0) (x : X) (y : Y) :
    (half G).μ x y = (G.μ x y + row G x * col G y)/2 := by
  rw [Game.μ,total_half G ht,div_one]
  rfl

/-- Off-support pairs use two identical constants in an enlarged comparison alphabet
(PRODUCT_CODE.md §2). -/
theorem compare (h : Comparison G) : Comparison (half G) := by
  obtain ⟨C,_,f,g,k⟩ := h
  refine ⟨Option C,inferInstance,fun x y a => if G.μ x y = 0 then none else some (f x y a),
    fun x y b => if G.μ x y = 0 then none else some (g x y b),?_⟩
  intro x y a b
  by_cases l : G.μ x y = 0 <;> simp [half,l,k]

#print axioms total_half
#print axioms rule
#print axioms compare
end MIPStar.GapFormal.Law
