import Connes.GapFormal.Schedules

/-! PRODUCT_CODE.md §2. Independent coordinates with distinct finite alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}


/-- Product weights and all-win predicate as in Game.pow, allowing different factors
(PRODUCT_CODE.md §2). -/
def game (G : ∀ i, Game (X i) (Y i) (A i) (B i)) :
    Game (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) where
  w x y := ∏ i, (G i).w (x i) (y i)
  w_nonneg _ _ := prod_nonneg fun i _ => (G i).w_nonneg _ _
  V x y a b := decide (∀ i, (G i).V (x i) (y i) (a i) (b i) = true)

/-- The identical-coordinate construction is the library's original power (PRODUCT_CODE.md §2). -/
lemma constant {U V C D : Type} (G : Game U V C D) :
    game (fun _ : Fin n => G) = G.pow n := rfl

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

/-- Factor a double sum of coordinate products over dependent tuples (PRODUCT_CODE.md §2). -/
lemma sum_pi (f : ∀ i, X i → Y i → ℝ) :
    ∑ x : ∀ i, X i, ∑ y : ∀ i, Y i, ∏ i, f i (x i) (y i) = ∏ i, ∑ a, ∑ b, f i a b := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]

variable (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- The total weight is the product of the individual weights (PRODUCT_CODE.md §2). -/
lemma total : (game G).total = ∏ i, (G i).total :=
  sum_pi (fun i => (G i).w)

/-- The normalized question law factors coordinate by coordinate (PRODUCT_CODE.md §2). -/
lemma law (x : ∀ i, X i) (y : ∀ i, Y i) :
    (game G).μ x y = ∏ i, (G i).μ (x i) (y i) := by
  simp only [Game.μ,total,prod_div_distrib]
  rfl

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- Product of the correlations on the individual alphabets (PRODUCT_CODE.md §2). -/
def corr (p : ∀ i, Corr (X i) (Y i) (A i) (B i)) :
    Corr (∀ i, X i) (∀ i, Y i) (∀ i, A i) (∀ i, B i) :=
  fun x y a b => ∏ i, p i (x i) (y i) (a i) (b i)

/-- The success of a product correlation is the product of its successes (PRODUCT_CODE.md §2). -/
lemma chance (p : ∀ i, Corr (X i) (Y i) (A i) (B i)) :
    (game G).winProb (corr p) = ∏ i, (G i).winProb (p i) := by
  unfold Game.winProb
  rw [← sum_pi]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, law]
  congr 1
  simp only [game,corr,Game.ite_forall_prod]
  exact sum_pi (fun i a b => if (G i).V (x i) (y i) a b then p i (x i) (y i) a b else 0)

#print axioms constant
#print axioms law
#print axioms chance
end MIPStar.GapFormal.Independent
