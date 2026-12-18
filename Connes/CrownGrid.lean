module

public import Connes.CrownForm
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module

@[expose] public section
/-! FINITE2 §2. The regular Heisenberg array. For one family of lines use the
plain second-coordinate average. For the other change the last coordinate by ij. -/

namespace MIPStar.Connes.Crown.Grid

open Finset
noncomputable section

/-- The nineteen possible exponents of a unipotent root. -/
abbrev F := ZMod 19

instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniform mean, normalized explicitly to use real scalar multiplication. -/
def avg (f : F → E) := (1/19 : ℝ) • ∑ i, f i

theorem avg_eq (f : F → ℝ) : avg f = (1/19) * ∑ i, f i := rfl

theorem avg_congr {f g : F → E} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_const (x : E) : avg (fun _ => x) = x := by
  rw [avg, sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem avg_add (f g : F → E) : avg (fun i => f i + g i) = avg f + avg g := by
  rw [avg, sum_add_distrib, smul_add]
  rfl

theorem avg_sub (f g : F → E) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg, sum_sub_distrib, smul_sub]
  rfl

theorem avg_mul (x : ℝ) (f : F → ℝ) : avg (fun i => x * f i) = x * avg f := by
  rw [avg_eq, ← mul_sum, avg_eq]
  ring

theorem avg_comm (f : F → F → E) :
    avg (fun i => avg (f i)) = avg (fun j => avg fun i => f i j) := by
  simp only [avg, ← Finset.smul_sum]
  rw [sum_comm]

theorem avg_eval {I : Type*} (f : F → I → E) (i : I) :
    avg f i = avg (fun j => f j i) := by
  rw [avg, Pi.smul_apply, sum_apply, avg]

theorem avg_equiv (e : Equiv.Perm F) (f : F → E) :
    avg (fun i => f (e i)) = avg f := by
  rw [avg, Equiv.sum_comp, avg]

theorem avg_mono {f g : F → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  rw [avg_eq, avg_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by norm_num)

theorem avg_le {f : F → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) : avg f ≤ x :=
  (avg_mono (g := fun _ => x) h).trans_eq (avg_const _)

/-- Product of real inner products with uniform weights. -/
def prodForm (b : Form E) : Form (F → E) where
  dot f g := avg fun i => b.dot (f i) (g i)
  flip f g := avg_congr fun _ => b.flip _ _
  add f g h := by simp only [Pi.add_apply, b.add, avg_add]
  scale a f g := by simp only [Pi.smul_apply, b.scale, avg_mul]
  pos f := by
    have k := avg_mono (f := fun _ => 0) (g := fun i => b.dot (f i) (f i))
      (fun _ => b.pos _)
    rwa [avg_const] at k

theorem dot_sum (b : Form E) (f : F → E) (x : E) (s : Finset F) :
    b.dot (∑ j ∈ s, f j) x = ∑ j ∈ s, b.dot (f j) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty, zero_smul, zero_mul] using b.scale 0 x x
  | insert a s h ih => rw [sum_insert h, sum_insert h, b.add, ih]

theorem dot_avg (b : Form E) (f : F → E) (x : E) :
    b.dot (avg f) x = avg (fun j => b.dot (f j) x) := by
  rw [avg, b.scale, dot_sum, avg_eq]

/-- Projection onto constants in one coordinate. -/
def uniform (f : F → E) (_ : F) := avg f

theorem uniform_proj (b : Form E) : (prodForm b).Projection uniform where
  adj f g := by
    change avg (fun i => b.dot (avg f) (g i)) = avg (fun i => b.dot (f i) (avg g))
    calc
      _ = b.dot (avg f) (avg g) := by
        rw [b.flip (avg f) (avg g), dot_avg]
        exact avg_congr fun i => b.flip _ _
      _ = _ := dot_avg _ _ _
  idem f := by funext i; exact avg_const _
  diff f g := by funext i; exact avg_sub f g

theorem prod_proj {b : Form E} {P : E → E} (h : b.Projection P) :
    (prodForm b).Projection (fun f i => P (f i)) where
  adj _ _ := avg_congr fun _ => h.adj _ _
  idem _ := funext fun _ => h.idem _
  diff _ _ := funext fun _ => h.diff _ _

/-- Three coordinates (i,j,k), with k the central exponent. -/
abbrev Array19 (E : Type*) := F → F → F → E

abbrev dot3 (b : Form E) : Form (Array19 E) := prodForm (prodForm (prodForm b))

theorem dot3_eq (b : Form E) (f g : Array19 E) :
    (dot3 b).dot f g = avg fun i => avg fun j => avg fun k => b.dot (f i j k) (g i j k) :=
  rfl

def skew (f : Array19 E) (i j k : F) := f i j (k-i*j)
def unskew (f : Array19 E) (i j k : F) := f i j (k+i*j)
def P (f : Array19 E) := unskew (uniform (skew f))
def Q (f : Array19 E) (i : F) := uniform (f i)
def Z (f : Array19 E) (i j : F) := uniform (f i j)

omit [AddCommGroup E] [Module ℝ E] in
theorem skew_cancel (f : Array19 E) : skew (unskew f) = f := by
  funext i j k
  simp only [skew, unskew, sub_add_cancel]

omit [AddCommGroup E] [Module ℝ E] in
theorem unskew_cancel (f : Array19 E) : unskew (skew f) = f := by
  funext i j k
  simp only [skew, unskew, add_sub_cancel_right]

theorem unskew_adj (b : Form E) (f g : Array19 E) :
    (dot3 b).dot (unskew f) g = (dot3 b).dot f (skew g) := by
  rw [dot3_eq, dot3_eq]
  apply avg_congr
  intro i
  apply avg_congr
  intro j
  have h := avg_equiv (Equiv.addRight (i*j))
    (fun k => b.dot (f i j k) (skew g i j k))
  simpa only [Equiv.coe_addRight, skew, unskew, add_sub_cancel_right] using h

theorem P_proj (b : Form E) : (dot3 b).Projection P where
  adj x y := by
    rw [P, P, unskew_adj, (uniform_proj (prodForm (prodForm b))).adj,
      (dot3 b).flip x, unskew_adj, (dot3 b).flip (uniform (skew y))]
  idem x := by
    rw [P, P, skew_cancel, (uniform_proj (prodForm (prodForm b))).idem]
  diff x y := by
    rw [P, P, P, show skew (x-y) = skew x - skew y from rfl,
      (uniform_proj (prodForm (prodForm b))).diff]
    rfl

theorem Q_proj (b : Form E) : (dot3 b).Projection Q :=
  prod_proj (uniform_proj (prodForm b))

theorem Z_proj (b : Form E) : (dot3 b).Projection Z :=
  prod_proj (prod_proj (uniform_proj b))

theorem P_eval (f : Array19 E) (i j k : F) :
    P f i j k = avg fun l => f l j (k+(i-l)*j) := by
  simp only [P, unskew, uniform, avg_eval, skew, sub_mul, ← add_sub_assoc]

theorem Q_eval (f : Array19 E) (i j k : F) : Q f i j k = avg fun l => f i l k :=
  avg_eval (f i) k

theorem Z_eval (f : Array19 E) (i j k : F) : Z f i j k = avg (f i j) := rfl

#print axioms P_proj
#print axioms Q_proj
#print axioms Z_proj

end
end MIPStar.Connes.Crown.Grid
