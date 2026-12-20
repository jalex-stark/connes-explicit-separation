import Connes.GapFormal.FirstFormula

/-! costfirst.tex. Products along paths and the two input polynomials. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]

variable {n m : ℕ} {f g : F → F} {I : Type}

/-- Multiplication by a constant preserves a degree bound (sec:intermediate). -/
lemma scale (a : F) (h : Degree n f) : Degree n (fun t => a*f t) := by
  simpa only [zero_add] using (Degree.const 0 a).mul h

/-- Bound the degree of a product over a finite subset (sec:intermediate). -/
lemma finite_product (v : I → F → F) (h : ∀ i, Degree n (v i)) (s : Finset I) :
    Degree (#s*n) (fun t => ∏ i ∈ s, v i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Degree.const (#(∅:Finset I)*n) (1:F)
  | @insert i s k ih =>
    simp only [card_insert_of_notMem k,add_mul,one_mul,prod_insert k,add_comm (#s*n)]
    exact (h i).mul ih

/-- Bound the degree of a product over the full index type (sec:intermediate). -/
lemma prod_all [Fintype I] (v : I → F → F) (h : ∀ i, Degree n (v i)) :
    Degree (Fintype.card I*n) (fun t => ∏ i, v i t) := by
  simpa only [card_univ] using finite_product v h univ

/-- Uniform bound on the degree in each separate coordinate (sec:intermediate). -/
def Individual (n : ℕ) (f : Wide.V F → F) : Prop :=
  ∀ j : Fin 153, ∀ z : Wide.V F, Degree n (fun t => f (Function.update z j t))

/-- A single-coordinate update is affine in its replacement value (sec:intermediate). -/
lemma smUpdate (x : Wide.V F) (i j : Fin 153) :
    Degree 1 (fun t => Function.update x i t j) := by
  by_cases k : j = i
  · subst j
    rw [show (fun t => Function.update x i t i) = id from
      funext fun t => Function.update_self i t x]
    exact Degree.identity
  simp only [Function.update_of_ne k]
  exact Degree.const 1 _

/-- Applying a bit extractor to an affine input gives degree at most two (sec:intermediate). -/
lemma split_degree (r : Root F) (i : Fin 2) (h : Degree 1 f) :
    Degree 2 (fun t => splitBit r i (f t)) := by
  have k : Degree 2 (fun t => Root.low (f t)) := (h.pow 2).add (h.mono (by decide))
  by_cases e : i = 0
  · simp only [splitBit,if_pos e]
    exact (h.mono (by decide : 1 ≤ 2)).add (scale r.val k)
  simp only [splitBit,if_neg e]
  exact k

#print axioms prod_all
#print axioms split_degree
end MIPStar.GapFormal.ScalePrice.First
