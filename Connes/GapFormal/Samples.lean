import Connes.GapFormal.Conditional

/-! Dinur/paper/power.tex lem:expose. Resampling one coordinate of the
paired questions leaves the product expectation unchanged. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset Function

/-- All paired questions, before flags or erasures (lem:expose). -/
abbrev Sample (n : ℕ) (X Y : Type) := Fin n → X × Y

variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Probability of the entire tuple of pairs (lem:expose). -/
def prob (z : Sample n X Y) := ∏ i, G.μ (z i).1 (z i).2

/-- Expectation under the paired product law (lem:expose). -/
def expect (f : Sample n X Y → ℝ) := ∑ z, prob G z * f z

/-- Add two payoffs under the product expectation (lem:expose). -/
lemma expect_add (f g : Sample n X Y → ℝ) :
    expect G (fun z => f z + g z) = expect G f + expect G g := by
  simp only [expect,mul_add,sum_add_distrib]

/-- Subtract two payoffs under the product expectation (lem:expose). -/
lemma expect_sub (f g : Sample n X Y → ℝ) :
    expect G (fun z => f z - g z) = expect G f - expect G g := by
  simp only [expect,mul_sub,sum_sub_distrib]

/-- Factor a scalar out of the product expectation (lem:expose). -/
lemma expect_scale (r : ℝ) (f : Sample n X Y → ℝ) :
    expect G (fun z => r * f z) = r * expect G f := by
  simp only [expect,Finset.mul_sum,mul_left_comm r]

/-- Interchange product expectation with a finite sum (lem:expose). -/
lemma expect_sum {I : Type} [Fintype I] (f : Sample n X Y → I → ℝ) :
    expect G (fun z => ∑ i, f z i) = ∑ i, expect G (fun z => f z i) := by
  simp only [expect,Finset.mul_sum]
  rw [sum_comm]

variable [Fintype A] [Fintype B]

/-- Rewrite a string of pairs as the two questions of the powered game (lem:expose). -/
lemma expect_split (f : Sample n X Y → ℝ) :
    expect G f = ∑ x, ∑ y, (G.pow n).μ x y * f (fun i => (x i, y i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)
  unfold expect
  rw [← Equiv.sum_comp e.symm (fun z => prob G z * f z),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Game.μ_pow]
  rfl

/-- A constant payoff averages to itself under the normalized product law (lem:expose). -/
lemma expect_const (ht : G.total ≠ 0) (r : ℝ) :
    expect (n := n) G (fun _ => r) = r := by
  rw [expect_split]
  exact avg_const _ (by rw [Game.total_pow]; exact pow_ne_zero _ ht) _

/-- A pointwise inequality passes to the product expectation (lem:expose). -/
lemma expect_mono {f g : Sample n X Y → ℝ} (h : ∀ z, f z ≤ g z) :
    expect G f ≤ expect G g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z)
    (prod_nonneg fun _ _ => G.μ_nonneg _ _)

/-- Exchange one sampled question pair with a fresh pair (lem:expose). -/
private def exchange (i : Fin n) (v : Sample n X Y × X × Y) :=
  (update v.1 i v.2, v.1 i)

omit [Fintype X] [Fintype Y] in
/-- Exchanging twice restores both samples (lem:expose). -/
private lemma exchange_inv (i : Fin n) : Involutive (exchange (X := X) (Y := Y) i) := by
  rintro ⟨z,x,y⟩
  simp only [exchange,update_self,update_idem,update_eq_self]

omit [Fintype A] [Fintype B] in
/-- The exchange preserves the product weight (lem:expose). -/
private lemma exchange_prob (i : Fin n) (z : Sample n X Y) (v : X × Y) :
    prob G (update z i v) * G.μ (z i).1 (z i).2 = prob G z * G.μ v.1 v.2 := by
  have he : (∏ j ∈ univ.erase i, G.μ (update z i v j).1 (update z i v j).2) =
      ∏ j ∈ univ.erase i, G.μ (z j).1 (z j).2 := by
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => G.μ (z j).1 (z j).2)
    (mem_univ i),he,update_self]
  ring

/-- The exposure step uses the original joint law, including its dependence (lem:expose). -/
theorem resample (ht : G.total ≠ 0) (i : Fin n) (f : Sample n X Y → ℝ) :
    expect G (fun z => avg G (fun x y => f (update z i (x,y)))) = expect G f := by
  let H := fun v : Sample n X Y × X × Y => prob G v.1 * G.μ v.2.1 v.2.2 * f v.1
  have e := Equiv.sum_comp (Involutive.toPerm (exchange i) (exchange_inv i)) H
  have he (v : Sample n X Y × X × Y) :
      H ((Involutive.toPerm (exchange i) (exchange_inv i)) v) =
      prob G v.1 * G.μ v.2.1 v.2.2 * f (update v.1 i v.2) := by
    exact congrArg (· * f (update v.1 i v.2)) (exchange_prob G i v.1 v.2)
  simp only [he] at e
  simp only [H,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,G.sum_μ ht,mul_one] at e
  simp only [expect,avg,Finset.mul_sum]
  simpa only [mul_assoc] using e

#print axioms resample
end MIPStar.GapFormal
