import Connes.GapFormal.RankOneDegree

/-! Dinur/paper/costdirections.tex. Extract top homogeneous parts
by evaluating on x_i t^(i²). Keep a degree bound even when a top
coefficient vanishes at the chosen x. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Polynomial
open scoped Polynomial


/-- A polynomial representative of degree at most n with prescribed coefficient at n
(sec:directions). -/
def Highest (n : ℕ) (a : F) (f : F → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ n ∧ p.coeff n = a ∧ ∀ t, p.eval t = f t

namespace Highest
variable {n m : ℕ} {a b : F} {f g : F → F}

/-- Forget the top coefficient and retain the degree bound (sec:directions). -/
lemma degree (h : Highest n a f) : Degree n f := by
  obtain ⟨p,hp,_,he⟩ := h
  exact ⟨p,hp,he⟩

/-- A single degree-n monomial has its stated coefficient at n (sec:directions). -/
lemma term (n : ℕ) (b : F) : Highest n b (fun t => b*t^n) :=
  ⟨C b*X^n,natDegree_C_mul_X_pow_le _ _,by simp,fun t => by simp⟩

/-- A constant is its own coefficient of degree zero (sec:directions). -/
lemma const (a : F) : Highest 0 a (fun _ => a) := ⟨C a,by simp,by simp,fun _ => eval_C⟩

/-- Multiply top coefficients while adding the two degree bounds (sec:directions). -/
lemma mul (h : Highest n a f) (k : Highest m b g) :
    Highest (n+m) (a*b) (fun t => f t*g t) := by
  obtain ⟨p,hp,e,r⟩ := h
  obtain ⟨q,hq,e',s⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    by rw [coeff_mul_add_eq_of_natDegree_le hp hq,e,e'],fun t => by rw [eval_mul,r,s]⟩

/-- Scale the tracked coefficient with the function (sec:directions). -/
lemma scale (b : F) (h : Highest n a f) : Highest n (b*a) (fun t => b*f t) := by
  simpa only [zero_add] using (const b).mul h

/-- A strict increase in the degree bound gives a zero coefficient at the new bound
(sec:directions). -/
lemma raise (h : Highest n a f) (e : n < m) : Highest m 0 f := by
  obtain ⟨p,hp,_,r⟩ := h
  exact ⟨p,hp.trans e.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt e),r⟩

/-- Track the product of the designated coefficients through a finite product (sec:directions). -/
lemma prod {I : Type} {w : I → ℕ} {a : I → F} {f : I → F → F}
    (s : Finset I) (h : ∀ i, Highest (w i) (a i) (f i)) :
    Highest (∑ i ∈ s, w i) (∏ i ∈ s, a i) (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

/-- At a common degree bound, the coefficients of a sum add (sec:directions). -/
lemma sum {I : Type} [Fintype I] {a : I → F} {f : I → F → F}
    (h : ∀ i, Highest n (a i) (f i)) :
    Highest n (∑ i, a i) (fun t => ∑ i, f i t) := by
  choose p hp e r using h
  exact ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    by rw [finset_sum_coeff]; simp only [e],fun t => by simp only [eval_finset_sum,r]⟩

/-- Below the field size a vanishing function has zero coefficient at the designated degree
(sec:directions). -/
lemma vanish [Fintype F] (h : Highest n a f) (k : n < Fintype.card F)
    (z : ∀ t, f t = 0) : a = 0 := by
  obtain ⟨p,hp,e,r⟩ := h
  by_cases u : p = 0
  · simpa [u] using e.symm
  have l := root_set u hp
  simp only [r,z,filter_true,card_univ] at l
  exact (k.not_ge l).elim

end Highest
#print axioms Highest.mul
#print axioms Highest.prod
#print axioms Highest.sum
#print axioms Highest.vanish
end MIPStar.GapFormal.ScalePrice.Codes
