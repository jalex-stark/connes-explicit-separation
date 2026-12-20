import Connes.GapFormal.HankelMinor

/-! Dinur/paper/costdirections.tex eq:capacity. Form each label as
a product of fourteen determinants, with an empty determinant equal
to one. Its greatest-weight part is the prescribed monomial. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Adjacent Polynomial
variable (a : Exponent) (x : Point F)

/-- Determinant on the sparse positions in one layer (eq:capacity). -/
def factor (k : Fin 14) (x : Point F) :=
  (Block.minor _ (Block.of_sparse (sparse a k)) x).det

/-- Product of fourteen shifted Hankel determinants (eq:capacity). -/
def label (x : Point F) := ∏ k, factor a k x

/-- Weighted degree of the target exponent vector (eq:capacity). -/
def order (a : Exponent) := ∑ i, (a.val i).val*i.val^2
/-- Monomial with the prescribed coordinate multiplicities (eq:capacity). -/
def mono (a : Exponent) (x : Point F) := ∏ i, x i^(a.val i).val

/-- The highest coefficient of one determinant uses exactly its layer's coordinates
(eq:capacity). -/
lemma factor_high (k) : Highest (∑ i ∈ Adjacent.layer a k, i.val^2) (∏ i ∈ Adjacent.layer a k, x i)
    (fun t => factor a k (dilate x t)) := by
  let l := (Adjacent.layer a k).orderEmbOfFin rfl
  have e : (∑ j, (l j).val^2) = ∑ i ∈ Adjacent.layer a k, i.val^2 := by
    rw [← sum_image l.injective.injOn (f:=fun i => i.val^2),
      image_orderEmbOfFin_univ]
  have f : (∏ j, x (l j)) = ∏ i ∈ Adjacent.layer a k, x i := by
    rw [← prod_image l.injective.injOn (f:=x),image_orderEmbOfFin_univ]
  rw [← e,← f]
  exact Block.highest _ (Block.of_sparse (sparse a k)) x

/-- The highest weighted coefficient of the product is the target monomial (eq:capacity). -/
theorem leading : Highest (order a) (mono a x) (fun t => label a (dilate x t)) := by
  have m := Highest.prod (w:=fun k => ∑ i ∈ Adjacent.layer a k, i.val^2)
    (a:=fun k => ∏ i ∈ Adjacent.layer a k, x i)
    (f:=fun k t => factor a k (dilate x t)) univ (factor_high a x)
  rw [Adjacent.weight,Adjacent.product] at m
  exact m

/-- The product has degree at most fourteen along every allowed direction (eq:capacity). -/
theorem legal : Legal (label a (F:=F)) := by
  intro z s
  have d : ∀ k, Degree 1 (fun t => factor a k (z+t • direction s)) :=
    fun k => Block.degree _ (Block.of_sparse (sparse a k)) z s
  choose p hp r using d
  refine ⟨∏ k, p k,?_,fun t => by simp only [eval_prod,r,label]⟩
  exact (natDegree_prod_le ..).trans ((sum_le_sum (s:=univ) fun k _ => hp k).trans_eq (by simp))

/-- The weighted degree lies strictly below the chosen field size (eq:capacity). -/
lemma order_lt : order a < 2^18 := by
  have e : order a ≤ ∑ _ : Fin 18, 14*17^2 := by
    apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  omega

#print axioms leading
#print axioms legal
#print axioms order_lt
end MIPStar.GapFormal.ScalePrice.Codes
