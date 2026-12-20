import Connes.GapFormal.UniformMap

/-! Dinur/paper/costpacked.tex, the exponential moment. Write the
length as 2Tr to avoid fractional exponents in the Markov estimate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Uniformly sampling a whole list factors the expected product over its indices (sec:packed). -/
lemma independent (I : Type) {A : Type} [Fintype I] [Fintype A] [Nonempty A]
    (f : A → ℝ) :
    (Draw.uniform (I → A)).E (fun z => ∏ i, f (z i)) = ((Draw.uniform A).E f)^Fintype.card I := by
  have e : ∑ z : I → A, ∏ i, f (z i) = (∑ x, f x)^Fintype.card I := by
    simpa only [prod_const,card_univ] using (Fintype.prod_sum (fun _ : I => f)).symm
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,e,Fintype.card_fun,Nat.cast_pow,← inv_pow,
    mul_pow]

/-- Estimate the list moment by eight to the r using the exponential bound (sec:packed). -/
lemma exponential {T r : ℕ} (ht : 0 < T) (hr : 0 < r) :
    (1+(T:ℝ)⁻¹)^(2*T*r) < (8:ℝ)^r := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have k : (1+(T:ℝ)⁻¹)^(2*T) < (8:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1+(T:ℝ)⁻¹ ≤ Real.exp (T:ℝ)⁻¹ by
        rw [add_comm]
        exact Real.add_one_le_exp _) _).trans_lt ?_
    rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_inv_cancel₀ h.ne',
      ← Nat.cast_ofNat (n:=2),Real.exp_nat_mul]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  rw [pow_mul]
  exact pow_lt_pow_left₀ k (by positivity) hr.ne'

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A] (p : A → Prop) [DecidablePred p]

/-- Number of entries of the sampled list satisfying the indicated predicate (sec:packed). -/
def count (v : I → A) := #{i | p (v i)}

omit [Fintype A] [Nonempty A] in
/-- Write two to the hit count as the product of the single-entry factors (sec:packed). -/
lemma produce (v : I → A) :
    (2:ℝ)^count p v = ∏ i, if p (v i) then 2 else 1 := by
  rw [← prod_filter,prod_const]
  rfl

/-- The exponential moment of the zero count is below eight to the r (sec:packed). -/
theorem moment {T r : ℕ} (ht : 0 < T) (hr : 0 < r) (m : Fintype.card I = 2*T*r)
    (hf : (Draw.uniform A).E (fun x => if p x then 2 else 1) = 1+(T:ℝ)⁻¹) :
    (Draw.uniform (I → A)).E (fun v => 2^count p v) < 8^r := by
  simp_rw [produce]
  rw [independent I (fun x => if p x then 2 else 1),hf,m]
  exact exponential ht hr

#print axioms independent
#print axioms exponential
#print axioms moment
end MIPStar.GapFormal.ScalePrice.Lists
