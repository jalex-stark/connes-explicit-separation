import Connes.Dinur.BridgeJoin.Pair
import Connes.GapFormal.FactorsGame
import Connes.GapFormal.Conditional

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Resample any one heterogeneous pair. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Fin n → Type}

section
open Function

/-- All paired questions, before flags or erasures. -/
abbrev Sample (X Y : Fin n → Type) := ∀ i, X i × Y i

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- Probability of the entire tuple of pairs. -/
def prob (z : Sample X Y) := ∏ i, (G i).μ (z i).1 (z i).2

/-- Expectation under the paired product law. -/
def expect (f : Sample X Y → ℝ) := ∑ z, prob G z * f z

/-- Expectation of a sum of two observables. -/
lemma expect_add (f g : Sample X Y → ℝ) :
    expect G (fun z => f z + g z) = expect G f + expect G g := by
  simp only [expect,mul_add,sum_add_distrib]

/-- Expectation of a difference of observables. -/
lemma expect_sub (f g : Sample X Y → ℝ) :
    expect G (fun z => f z - g z) = expect G f - expect G g := by
  simp only [expect,mul_sub,sum_sub_distrib]

/-- Pull a scalar out of the product expectation. -/
lemma expect_scale (r : ℝ) (f : Sample X Y → ℝ) :
    expect G (fun z => r * f z) = r * expect G f := by
  simp only [expect,Finset.mul_sum,mul_left_comm r]

/-- Interchange the product expectation and a finite sum. -/
lemma expect_sum {I : Type} [Fintype I] (f : Sample X Y → I → ℝ) :
    expect G (fun z => ∑ i, f z i) = ∑ i, expect G (fun z => f z i) := by
  simp only [expect,Finset.mul_sum]
  rw [sum_comm]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [(i : Fin n) → Fintype (A i)] [(i : Fin n) → Fintype (B i)] in
/-- Regroup paired samples into a pair of question tuples. -/
lemma expect_split (f : Sample X Y → ℝ) :
    expect G f = ∑ x, ∑ y, (game G).μ x y * f (fun i => (x i, y i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) X Y
  unfold expect
  rw [← Equiv.sum_comp e.symm (fun z => prob G z * f z),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [law]
  rfl

/-- A constant has that expectation under the normalized product law. -/
lemma expect_const (ht : ∀ i, (G i).total ≠ 0) (r : ℝ) :
    expect G (fun _ => r) = r := by
  rw [expect_split]
  exact avg_const _ (by rw [total]; exact prod_ne_zero_iff.mpr fun i _ => ht i) _

/-- Expectation preserves pointwise inequalities. -/
lemma expect_mono {f g : Sample X Y → ℝ} (h : ∀ z, f z ≤ g z) :
    expect G f ≤ expect G g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z)
    (prod_nonneg fun i _ => (G i).μ_nonneg _ _)

/-- Exchange a selected question pair with a fresh pair of the same type. -/
private def exchange (i : Fin n) (v : Sample X Y × X i × Y i) :=
  (update v.1 i v.2, v.1 i)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- The coordinate exchange is its own inverse. -/
private lemma exchange_inv (i : Fin n) : Involutive (exchange (X := X) (Y := Y) i) := by
  rintro ⟨z,x,y⟩
  simp only [exchange,update_self,update_idem,update_eq_self]

omit [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
/-- Exchanging pairs preserves the weight even for different alphabets. -/
private lemma exchange_prob (i : Fin n) (z : Sample X Y) (v : X i × Y i) :
    prob G (update z i v) * (G i).μ (z i).1 (z i).2 = prob G z * (G i).μ v.1 v.2 := by
  have he : (∏ j ∈ univ.erase i, (G j).μ (update z i v j).1 (update z i v j).2) =
      ∏ j ∈ univ.erase i, (G j).μ (z j).1 (z j).2 := by
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => (G j).μ (z j).1 (z j).2)
    (mem_univ i),he,update_self]
  ring

/-- The exposure step uses the original joint law, including its dependence. -/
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

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Coordinatewise conditional erasure. -/
section
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function

variable {ι κ D : Type} {i j : Fin n}

/-- At this coordinate only the left input is used. -/
def LeftAt (i : Fin n) (f : Sample X Y → D) : Prop :=
  ∀ z x y y', f (update z i (x,y)) = f (update z i (x,y'))

/-- At this coordinate only the right input is used. -/
def RightAt (i : Fin n) (f : Sample X Y → D) : Prop :=
  ∀ z x x' y, f (update z i (x,y)) = f (update z i (x',y))

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] (G : ∀ i, Game (X i) (Y i) (A i) (B i))

/-- Retain the right question at i and average over the left one. -/
def eraseL [∀ i, Nonempty (X i)] (i : Fin n) (M : Sample X Y → Op ι) (z : Sample X Y) :=
  mix (leftLaw (G i) (z i).2) (fun x => M (update z i (x,(z i).2)))

/-- Retain the left question at i and average over the right one. -/
def eraseR [∀ i, Nonempty (Y i)] (i : Fin n) (N : Sample X Y → Op κ) (z : Sample X Y) :=
  mix (rightLaw (G i) (z i).1) (fun y => N (update z i ((z i).1,y)))

variable {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- Erasing another coordinate preserves dependence on the left question here. -/
lemma LeftAt.erase [∀ i, Nonempty (X i)] (h : LeftAt i M) (hne : i ≠ j) :
    LeftAt i (eraseL G j M) := by
  intro z x y y'
  simp only [eraseL, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

/-- Erasing another coordinate preserves dependence on the right question here. -/
lemma RightAt.erase [∀ i, Nonempty (Y i)] (h : RightAt i N) (hne : i ≠ j) :
    RightAt i (eraseR G j N) := by
  intro z x x' y
  simp only [eraseR, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ] (ψ : ι × κ → ℂ)

/-- The shared mass of a pair of outcome effects, before summing over matching labels. -/
def joint (M : Sample X Y → Op ι) (N : Sample X Y → Op κ) : ℝ :=
  expect G fun z => pair ψ (M z) (N z)

/-- Average out the left question when the other operator sees only the right question. -/
lemma joint_eraseL [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (M : Sample X Y → Op ι)
    (h : RightAt i N) : joint G ψ (eraseL G i M) N = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_left (G i) (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseL, update_self, update_idem, pair_mix_l]
  apply congrArg (avg (G i))
  funext x y
  exact sum_congr rfl fun a _ => by rw [h z x a y]

/-- Average out the right question when the other operator sees only the left question. -/
lemma joint_eraseR [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (h : LeftAt i M)
    (N : Sample X Y → Op κ) : joint G ψ M (eraseR G i N) = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_right (G i) (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseR, update_self, update_idem, pair_mix_r]
  apply congrArg (avg (G i))
  funext x y
  exact sum_congr rfl fun b _ => by rw [h z x y b]

/-- One rejected cell of a fresh comparison, with effects indexed by its answers. -/
def miss (i : Fin n) (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) :=
  expect G fun z => ∑ a, ∑ b, if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (f b z)

/-- A left erasure off the tested coordinate preserves its expected loss. -/
lemma miss_eraseL [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (hne : j ≠ i)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) (h : ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => eraseL G j (e a)) f = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let N' := fun z : Sample X Y => if (G i).V (z i).1 (z i).2 a b then 0 else f b z
  have hn : RightAt j N' := by
    intro z x x' y
    simp only [N', update_of_ne hne.symm, h b z x x' y]
  have he (M' : Sample X Y → Op ι) :
      joint G ψ M' N' = expect G (fun z =>
        if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (M' z) (f b z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold N'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseL G ψ ht _ hn]

/-- A right erasure off the tested coordinate preserves its expected loss. -/
lemma miss_eraseR [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (hne : j ≠ i)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ) (h : ∀ a, LeftAt j (e a)) :
    miss G ψ i e (fun b => eraseR G j (f b)) = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let M' := fun z : Sample X Y => if (G i).V (z i).1 (z i).2 a b then 0 else e a z
  have hm : LeftAt j M' := by
    intro z x y y'
    simp only [M', update_of_ne hne.symm, h a z x y y']
  have he (N' : Sample X Y → Op κ) :
      joint G ψ M' N' = expect G (fun z =>
        if (G i).V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (N' z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold M'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseR G ψ ht hm]

end

end MIPStar.GapFormal.Independent

namespace MIPStar.GapFormal

/-- Constant families realize a power as an independent product (lem:expose). -/
abbrev copies (n : ℕ) {X Y A B : Type} (G : Game X Y A B) := fun _ : Fin n => G

/-- All paired questions, before flags or erasures (lem:expose). -/
abbrev Sample (n : ℕ) (X Y : Type) :=
  Independent.Sample (fun _ : Fin n => X) (fun _ => Y)

end MIPStar.GapFormal
