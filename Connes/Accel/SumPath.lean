module

public import Connes.Accel.Path

@[expose] public section
/-! Heat with inhomogeneous local errors. The transient is the first
half of the path. In the second half we add up the gap inequalities
using monotonicity of the energy. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown Finset

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}
  {q : ℝ} {f : ℕ → ℝ}

def Fees (U : Fin h → UnitaryMatrix d) (X : CMatrix d) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i < n, 0 ≤ f i ∧ Gap U (f i) (heat U i X)

theorem half_decay :
    (1 - (1/200:ℝ))^(2^20:ℕ) ≤ tiny 5420 := by
  apply (sq_le_sq₀ (by positivity : (0:ℝ) ≤ (1-1/200)^(2^20:ℕ)) (tiny_pos 5420).le).mp
  rw [← pow_mul,tiny_pow]
  exact decay _ (by decide)

private theorem fee_sum (hq : 0 ≤ q) (h : ∑ i ∈ range n, (f i)^2 ≤ n*q^2) :
    ∑ i ∈ range n, f i ≤ n*q := by
  have v := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at v
  apply le_of_sq_le_sq _ (by positivity)
  exact v.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring))

variable [NeZero d] [NeZero h]

theorem Fees.sums (h : Fees U X n f) (m : ℕ) :
    (200 + ((n-m:ℕ):ℝ))*cost U (heat U n X) ≤
      200*((1-1/200:ℝ)^(min n m)*cost U X + ∑ i ∈ range n, (f i)^2) ∧
    hsNorm (X - heat U n X) ≤
      30*(Real.sqrt (cost U X)-Real.sqrt (cost U (heat U n X))) + ∑ i ∈ range n, f i ∧
    ∀ Z, (metric d).dot (X-heat U n X) Z ≤
      (450*(Real.sqrt (cost U X)-Real.sqrt (cost U (heat U n X))) +
       30*(∑ i ∈ range n, f i))*Real.sqrt (cost U Z) := by
  induction n with
  | zero =>
    simp only [heat,pow_zero,Module.End.one_apply,one_mul,zero_tsub,Nat.cast_zero,
      Nat.zero_min,sum_range_zero,mul_zero,zero_mul,add_zero,sub_self,hsNorm_zero,le_refl,true_and]
    intro Z
    rw [← sub_self X,(metric d).sub,sub_self]
  | succ n ih =>
    let Y := heat U n X
    let T := matrixLazyMarkov U Y
    obtain ⟨a,b,c⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hf,g⟩ := h n (Nat.lt_succ_self n)
    have gap : cost U Y / 200 ≤ hsNorm (Y-T)^2 + (f n)^2 := g
    have drop : cost U T ≤ cost U Y - hsNorm (Y-T)^2 := by
      rw [cost_egy,cost_egy]
      exact finiteUCP_matrix_energy_drop U Y
    obtain ⟨l,r⟩ := scalar (cost_pos _ _) (hsNorm_nonneg _) hf drop gap
    have eq : heat U (n+1) X = T := by rw [heat,pow_succ',Module.End.mul_apply]
    rw [eq,sum_range_succ,sum_range_succ]
    change (200+((n-m:ℕ):ℝ))*cost U Y ≤ _ at a
    change hsNorm (X-Y) ≤ 30*(Real.sqrt (cost U X)-Real.sqrt (cost U Y)) + _ at b
    refine ⟨?_,?_,?_⟩
    · rcases lt_or_ge n m with hlt | hge
      · rw [min_eq_left hlt.le,Nat.sub_eq_zero_of_le hlt.le,Nat.cast_zero] at a
        rw [min_eq_left hlt,Nat.sub_eq_zero_of_le hlt,Nat.cast_zero,pow_succ]
        have hn : 0 ≤ ∑ i ∈ range n, (f i)^2 := sum_nonneg fun _ _ => sq_nonneg _
        linarith only [a,drop,gap,hn]
      · have u := drop.trans (sub_le_self _ (sq_nonneg _))
        rw [min_eq_right hge] at a
        rw [min_eq_right (by omega : m ≤ n+1),Nat.succ_sub hge,Nat.cast_succ]
        linarith only [a,drop,gap,u,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (n-m))]
    · linarith only [triangle X Y T,b,l]
    · intro Z
      have v := c Z
      change (metric d).dot (X-Y) Z ≤
        (450*(Real.sqrt (cost U X)-Real.sqrt (cost U Y)) + 30*(∑ i ∈ range n, f i))*_ at v
      have u : (metric d).dot (Y-T) Z ≤ _ :=
        (step_cs U Y Z).trans (mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg _))
      rw [show X-T = X-Y+(Y-T) by abel,(metric d).add]
      linarith only [u,v]

theorem Fees.estimate (h : Fees U X n f) (hn : n = 2^21) (hq : 0 ≤ q)
    (hx : tiny 5420 * cost U X ≤ q^2)
    (hf : ∑ i ∈ range n, (f i)^2 ≤ 2^20*q^2) :
    Estimate U n q X := by
  obtain ⟨u,v,w⟩ := h.sums (2^20)
  have b : (2:ℝ)^20 ≤ n := by rw [hn,Nat.cast_pow,Nat.cast_ofNat]; norm_num
  have t := fee_sum hq (hf.trans (mul_le_mul_of_nonneg_right b (sq_nonneg _)))
  refine ⟨v.trans (by linarith only [t,Real.sqrt_nonneg (cost U (heat U n X))]),?_,?_⟩
  · apply Real.sqrt_le_iff.mpr
    have l := (mul_le_mul_of_nonneg_right half_decay (cost_pos U X)).trans hx
    rw [min_eq_right (by rw [hn]; decide),show n-2^20=2^20 by rw [hn]; decide,
      Nat.cast_pow,Nat.cast_ofNat] at u
    generalize (1 - 1 / 200 : ℝ)^(2^20:ℕ) = c at u l
    exact ⟨by positivity,by linarith only [u,l,hf,sq_nonneg q]⟩
  · intro Z
    exact (w Z).trans (mul_le_mul_of_nonneg_right
      (by linarith only [t,Real.sqrt_nonneg (cost U (heat U n X))]) (Real.sqrt_nonneg _))

#print axioms Fees.estimate
end MIPStar.Connes.Accel
