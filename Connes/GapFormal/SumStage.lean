import Connes.GapFormal.CurveCov

/-! Dinur/paper/costtranscript.tex sec:sums. Individual degree
via polynomial representatives of univariate restrictions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section

/-- Existence of a univariate polynomial representative within the degree limit. -/
def Degree (n : ℕ) (f : F → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t

/-- A uniform degree bound on each single-coordinate restriction. -/
def Individual {m : ℕ} (n : ℕ) (f : (Fin m → F) → F) : Prop :=
  ∀ j : Fin m, ∀ z : Fin m → F, Degree n (fun t => f (Function.update z j t))

namespace Degree
variable {n m k : ℕ} {f g : F → F}

/-- Constant functions satisfy every degree bound. -/
lemma const (n : ℕ) (b : F) : Degree n (fun _ => b) :=
  ⟨C b,by simp,fun _ => eval_C⟩

/-- Enlarge a univariate degree allowance. -/
lemma mono (h : Degree n f) (e : n ≤ m) : Degree m f := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨p,hp.trans e,r⟩

/-- Adding two representatives preserves their common degree bound. -/
lemma add (h : Degree n f) (e : Degree n g) : Degree n (fun x => f x+g x) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p+q,(natDegree_add_le ..).trans (max_le hp hq),fun x => by rw [eval_add,r,s]⟩

/-- Multiply representatives by adding the degree allowances. -/
lemma mul (h : Degree n f) (e : Degree m g) : Degree (n+m) (fun x => f x*g x) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun x => by rw [eval_mul,r,s]⟩

/-- Raise a representative to a power by scaling the degree allowance. -/
lemma pow (h : Degree n f) (k : ℕ) : Degree (k*n) (fun x => f x^k) := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨p^k,(natDegree_pow_le ..).trans (Nat.mul_le_mul_left k hp),
    fun x => by rw [eval_pow,r]⟩

/-- A finite sum preserves a common univariate degree bound. -/
lemma sum {I : Type} [Fintype I] {v : I → F → F}
    (h : ∀ i, Degree n (v i)) : Degree n (fun x => ∑ i, v i x) := by
  choose p hp r using h
  exact ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    fun x => by simp only [eval_finset_sum,r]⟩

/-- Read a bounded-degree function from a fixed-length coefficient list. -/
theorem letters (h : Degree n f) : ∃ a : Fin (n+1) → F, ∀ x, evalAt x a = f x := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨array p,fun x => by rw [evalAt,rebuild p hp,r]⟩

end Degree

end

/-! Dinur/paper/costtranscript.tex. The suffix of the grid at
any stage. Peel off one grid index without a multiplicity factor (sec:sums). -/
/-- Eighteen indices into the fifteen chosen field elements. -/
abbrev Grid := Fin 18 → Fin 15

/-! The 18-stage and 153-stage transcripts use the same sum-check with different
grid sizes and bounds on the degree in each coordinate. -/
variable {m r : ℕ}

/-- Coordinates of the summation grid not yet fixed at a given stage. -/
abbrev Rest (r : ℕ) (j : Fin (m+1)) := {i : Fin m // j.val ≤ i.val} → Fin r

/-- Identify the initial suffix with the entire grid. -/
def firstGrid : (Fin m → Fin r) ≃ Rest r (0 : Fin (m+1)) where
  toFun v i := v i
  invFun w i := w ⟨i,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prepend a chosen index to the remaining suffix. -/
def combine (j : Fin m) (a : Fin r) (v : Rest r j.succ) : Rest r j.castSucc :=
  fun i => if h : j.val+1 ≤ i.val.val then v ⟨i.val,h⟩ else a

/-- Separate the next grid coordinate bijectively from the later ones. -/
def peel (j : Fin m) : (Fin r × Rest r j.succ) ≃ Rest r j.castSucc where
  toFun v := combine j v.1 v.2
  invFun v := (v ⟨j,le_rfl⟩,fun i => v ⟨i.val,le_trans (Nat.le_succ _) i.property⟩)
  left_inv v := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact dif_neg (Nat.not_succ_le_self _)
    · exact dif_pos i.property
  right_inv v := by
    funext i
    change combine j _ _ i = _
    unfold combine
    split
    · rfl
    · have m : i.val = j := Fin.ext (by have := i.property; simp at this; omega)
      exact congrArg v (Subtype.ext m.symm)

variable (E : Fin r ↪ F)
/-- Realize a grid index as a field point. -/
def grid (u : Fin m → Fin r) : Fin m → F := fun i => E (u i)

/-- Use challenges before the stage and grid entries at all remaining coordinates. -/
def fill (j : Fin (m+1)) (z : Fin m → F) (w : Rest r j) : Fin m → F :=
  fun i => if h : j.val ≤ i.val then E (w ⟨i,h⟩) else z i

/-- Partial sum after the specified number of challenges. -/
def claims (f : (Fin m → F) → F) (z : Fin m → F) (j : Fin (m+1)) := ∑ v : Rest r j, f (fill E j z v)

/-- The initial claim sums over the entire grid. -/
lemma initial (f : (Fin m → F) → F) (z : Fin m → F) : claims E f z 0 = ∑ u, f (grid E u) := by
  rw [claims,← (firstGrid (m:=m) (r:=r)).sum_comp]
  refine sum_congr rfl fun i _ => congrArg f ?_
  funext j
  simp [fill,firstGrid,grid]

/-- The last claim evaluates the function on the challenge point. -/
lemma terminal (f : (Fin m → F) → F) (z : Fin m → F) :
    claims E f z (Fin.last m) = f z := by
  letI : IsEmpty {i : Fin m // (Fin.last m).val ≤ i.val} :=
    ⟨fun i => (Nat.not_le.mpr i.val.isLt) i.property⟩
  rw [claims,Fintype.sum_unique]
  apply congrArg f
  funext i
  exact dif_neg (Nat.not_le.mpr i.isLt)

/-! The true polynomial
at a prefix depends only on that prefix, even on a failed label. -/
variable (j : Fin m) (z : Fin m → F) (v : Rest r j.succ)

/-- Extend the known prefix by zero outside its visible part. -/
def previous (j : Fin m) (u : Past F j) : Fin m → F :=
  fun i => if h : i.val < j.val then u ⟨i.val,h⟩ else 0

/-- Insert a current field value between the visible past and a fixed grid suffix. -/
def replace (u : Past F j) (v : Rest r j.succ) (t : F) :=
  Function.update (fill E j.succ (previous j u) v) j t

/-- Using the current challenge gives the next filled point. -/
lemma next_fill :
    replace E j (past j z) v (z j) = fill E j.succ z v := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill]
  rw [replace,Function.update_of_ne e]
  unfold fill
  simp only [Fin.val_succ]
  split
  · rfl
  · have h : i.val < j.val := by omega
    simp only [previous,dif_pos h,past]

/-- Using the next grid index gives the previous filled point. -/
lemma prev_fill (a : Fin r) :
    fill E j.castSucc z (combine j a v) = replace E j (past j z) v (E a) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill,combine]
  rw [replace,Function.update_of_ne e]
  by_cases h : i.val < j.val
  · have t : ¬ j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_neg t,dif_neg (not_le.mpr h),
      previous,dif_pos h,past]
  · have m : j.val < i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_pos m.le,
      dif_pos (show j.val+1 ≤ i.val from m),combine]

variable (f : (Fin m → F) → F)
/-- Univariate stage sum at a fixed visible prefix. -/
def partialAt (u : Past F j) (t : F) := ∑ v : Rest r j.succ, f (replace E j u v t)

/-- Evaluate the stage polynomial at the challenge to recover the next claim. -/
lemma current : claims E f z j.succ = partialAt E j f (past j z) (z j) := by
  simp only [claims,partialAt,next_fill]

/-- Sum the stage polynomial over the chosen nodes to recover the preceding claim. -/
lemma prior : claims E f z j.castSucc = ∑ i, partialAt E j f (past j z) (E i) := by
  rw [claims,← (peel (r:=r) j).sum_comp,Fintype.sum_prod_type]
  simp only [peel,Equiv.coe_fn_mk,prev_fill,partialAt]

/-- Bound the coefficient report for each stage by the individual degree. -/
theorem reportable {n : ℕ} (u : Past F j) (h : Individual n f) :
    ∃ a : Fin (n+1) → F, ∀ t, evalAt (n:=n) t a = partialAt E j f u t := by
  exact Degree.letters (Degree.sum
    (v:=fun v t => f (replace E j u v t)) (fun v => h j (fill E j.succ (previous j u) v)))

end MIPStar.GapFormal.ScalePrice.SumTest
