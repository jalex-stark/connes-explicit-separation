import Connes.GapFormal.FactorsPerfect
import Connes.GapFormal.Sharp

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Resample any one heterogeneous pair. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Function
/-- All paired questions, before flags or erasures (lem:expose). -/
abbrev Sample (X Y : Fin n → Type) := ∀ i, X i × Y i

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- Probability of the entire tuple of pairs (lem:expose). -/
def prob (z : Sample X Y) := ∏ i, (G i).μ (z i).1 (z i).2

/-- Expectation under the paired product law (lem:expose). -/
def expect (f : Sample X Y → ℝ) := ∑ z, prob G z * f z

/-- Expectation of a sum of two observables (lem:expose). -/
lemma expect_add (f g : Sample X Y → ℝ) :
    expect G (fun z => f z + g z) = expect G f + expect G g := by
  simp only [expect,mul_add,sum_add_distrib]

/-- Expectation of a difference of observables (lem:expose). -/
lemma expect_sub (f g : Sample X Y → ℝ) :
    expect G (fun z => f z - g z) = expect G f - expect G g := by
  simp only [expect,mul_sub,sum_sub_distrib]

/-- Pull a scalar out of the product expectation (lem:expose). -/
lemma expect_scale (r : ℝ) (f : Sample X Y → ℝ) :
    expect G (fun z => r * f z) = r * expect G f := by
  simp only [expect,Finset.mul_sum,mul_left_comm r]

/-- Interchange the product expectation and a finite sum (lem:expose). -/
lemma expect_sum {I : Type} [Fintype I] (f : Sample X Y → I → ℝ) :
    expect G (fun z => ∑ i, f z i) = ∑ i, expect G (fun z => f z i) := by
  simp only [expect,Finset.mul_sum]
  rw [sum_comm]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [(i : Fin n) → Fintype (A i)] [(i : Fin n) → Fintype (B i)] in
/-- Regroup paired samples into a pair of question tuples (lem:expose). -/
lemma expect_split (f : Sample X Y → ℝ) :
    expect G f = ∑ x, ∑ y, (game G).μ x y * f (fun i => (x i, y i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) X Y
  unfold expect
  rw [← Equiv.sum_comp e.symm (fun z => prob G z * f z),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [law]
  rfl

/-- A constant has that expectation under the normalized product law (lem:expose). -/
lemma expect_const (ht : ∀ i, (G i).total ≠ 0) (r : ℝ) :
    expect G (fun _ => r) = r := by
  rw [expect_split]
  exact avg_const _ (by rw [total]; exact prod_ne_zero_iff.mpr fun i _ => ht i) _

/-- Expectation preserves pointwise inequalities (lem:expose). -/
lemma expect_mono {f g : Sample X Y → ℝ} (h : ∀ z, f z ≤ g z) :
    expect G f ≤ expect G g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z)
    (prod_nonneg fun i _ => (G i).μ_nonneg _ _)

/-- Exchange a selected question pair with a fresh pair of the same type (lem:expose). -/
private def exchange (i : Fin n) (v : Sample X Y × X i × Y i) :=
  (update v.1 i v.2, v.1 i)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- The coordinate exchange is its own inverse (lem:expose). -/
private lemma exchange_inv (i : Fin n) : Involutive (exchange (X := X) (Y := Y) i) := by
  rintro ⟨z,x,y⟩
  simp only [exchange,update_self,update_idem,update_eq_self]

omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
/-- Exchanging pairs preserves the weight even for different alphabets (lem:expose). -/
private lemma exchange_prob (i : Fin n) (z : Sample X Y) (v : X i × Y i) :
    prob G (update z i v) * (G i).μ (z i).1 (z i).2 = prob G z * (G i).μ v.1 v.2 := by
  have he : (∏ j ∈ univ.erase i, (G j).μ (update z i v j).1 (update z i v j).2) =
      ∏ j ∈ univ.erase i, (G j).μ (z j).1 (z j).2 := by
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (G j).μ (z j).1 (z j).2)
    (mem_univ i),he,update_self]
  ring

/-- The exposure step uses the original joint law, including its dependence (lem:expose). -/
theorem resample (ht : ∀ i, (G i).total ≠ 0) (i : Fin n) (f : Sample X Y → ℝ) :
    expect G (fun z => avg (G i) (fun x y => f (update z i (x,y)))) = expect G f := by
  let H := fun v : Sample X Y × X i × Y i => prob G v.1 * (G i).μ v.2.1 v.2.2 * f v.1
  have e := Equiv.sum_comp (Involutive.toPerm (exchange i) (exchange_inv i)) H
  have he (v : Sample X Y × X i × Y i) :
      H ((Involutive.toPerm (exchange i) (exchange_inv i)) v) =
      prob G v.1 * (G i).μ v.2.1 v.2.2 * f (update v.1 i v.2) := by
    exact congrArg (· * f (update v.1 i v.2)) (exchange_prob G i v.1 v.2)
  simp only [he] at e
  simp only [H,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,(G i).sum_μ (ht i),mul_one] at e
  simp only [expect,avg,Finset.mul_sum]
  simpa only [mul_assoc] using e

#print axioms resample

end MIPStar.GapFormal.Independent
