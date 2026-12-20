import Connes.GapFormal.ShortLists

/-! Dinur/paper/costtranscript.tex sec:sums. Individual degree
via polynomial representatives of univariate restrictions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Existence of a univariate polynomial representative within the degree limit (sec:sums). -/
def Degree (n : ℕ) (f : F → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t

/-- A uniform degree bound on each single-coordinate restriction (sec:sums). -/
def Individual (n : ℕ) (f : Point F → F) : Prop :=
  ∀ j : Fin 18, ∀ z : Point F, Degree n (fun t => f (Function.update z j t))

namespace Degree
variable {n m k : ℕ} {f g : F → F}

/-- Constant functions satisfy every degree bound (sec:sums). -/
lemma const (n : ℕ) (b : F) : Degree n (fun _ => b) :=
  ⟨C b,by simp,fun _ => eval_C⟩

/-- Enlarge a univariate degree allowance (sec:sums). -/
lemma mono (h : Degree n f) (e : n ≤ m) : Degree m f := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨p,hp.trans e,r⟩

/-- Adding two representatives preserves their common degree bound (sec:sums). -/
lemma add (h : Degree n f) (e : Degree n g) : Degree n (fun x => f x+g x) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p+q,(natDegree_add_le ..).trans (max_le hp hq),fun x => by rw [eval_add,r,s]⟩

/-- Multiply representatives by adding the degree allowances (sec:sums). -/
lemma mul (h : Degree n f) (e : Degree m g) : Degree (n+m) (fun x => f x*g x) := by
  obtain ⟨p,hp,r⟩ := h
  obtain ⟨q,hq,s⟩ := e
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun x => by rw [eval_mul,r,s]⟩

/-- Raise a representative to a power by scaling the degree allowance (sec:sums). -/
lemma pow (h : Degree n f) (k : ℕ) : Degree (k*n) (fun x => f x^k) := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨p^k,(natDegree_pow_le ..).trans (Nat.mul_le_mul_left k hp),
    fun x => by rw [eval_pow,r]⟩

/-- A finite sum preserves a common univariate degree bound (sec:sums). -/
lemma sum {I : Type} [Fintype I] {v : I → F → F}
    (h : ∀ i, Degree n (v i)) : Degree n (fun x => ∑ i, v i x) := by
  choose p hp r using h
  exact ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    fun x => by simp only [eval_finset_sum,r]⟩

/-- Read a bounded-degree function from a fixed-length coefficient list (sec:sums). -/
theorem letters (h : Degree n f) : ∃ a : Fin (n+1) → F, ∀ x, evalAt x a = f x := by
  obtain ⟨p,hp,r⟩ := h
  exact ⟨array p,fun x => by rw [evalAt,rebuild p hp,r]⟩

end Degree
#print axioms Degree.pow
#print axioms Degree.sum
#print axioms Degree.letters
end MIPStar.GapFormal.ScalePrice.SumTest
