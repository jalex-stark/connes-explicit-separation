import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A second moment on a fixed sublist. Take x i = M(i) v and
c i ω = 1[X_i(ω)=a]/α(a) - 1. The hypotheses on the c's follow
in the paper from exact marginal frequencies and a relative error
on pairs. All sums here are finite, with arbitrary real weights. -/
namespace MIPStar.Connes.Dinur.Sampling
open Finset
noncomputable section
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
         {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
         (p : Ω → ℝ) (c : I → Ω → ℝ) (x : I → E)

def gram (i j : I) : ℝ := ∑ ω, p ω * c i ω * c j ω

theorem expand :
    (∑ ω, p ω * ‖∑ i, c i ω • x i‖ ^ 2) =
       ∑ i, ∑ j, gram p c i j * inner ℝ (x i) (x j) := by
  have e (ω : Ω) : p ω * ‖∑ i, c i ω • x i‖ ^ 2 =
      ∑ i, ∑ j, p ω * c i ω * c j ω * inner ℝ (x i) (x j) := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [gram, sum_mul]

theorem exact_pairwise {v : ℝ} (hd : ∀ i, gram p c i i = v)
    (ho : ∀ i j, i ≠ j → gram p c i j = 0) :
    (∑ ω, p ω * ‖∑ i, c i ω • x i‖ ^ 2) =
      v * ∑ i, ‖x i‖ ^ 2 := by
  rw [expand,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [hd,real_inner_self_eq_norm_sq]
  · intro j _ h
    rw [ho i j (Ne.symm h), zero_mul]
  · simp

theorem sparse_pairwise {v δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ i, gram p c i i = v)
    (ho : ∀ i j, i ≠ j → |gram p c i j| ≤ δ) :
    (∑ ω, p ω * ‖∑ i, c i ω • x i‖ ^ 2) ≤
       (v + (Fintype.card I : ℝ) * δ) * ∑ i, ‖x i‖ ^ 2 := by
  classical
  rw [expand]
  have cell (i j : I) :
      gram p c i j * inner ℝ (x i) (x j) ≤
       (if i = j then v*‖x i‖^2 else 0) + δ/2*‖x i‖^2 + δ/2*‖x j‖^2 := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, hd, real_inner_self_eq_norm_sq]
      linarith only [show 0 ≤ δ/2*‖x i‖^2 by positivity]
    rw [if_neg h]
    have a := mul_le_mul (ho i j h) (abs_real_inner_le_norm (x i) (x j))
                           (abs_nonneg _) hδ
    rw [← abs_mul] at a
    linarith only [(le_abs_self _).trans a, mul_nonneg hδ (sq_nonneg (‖x i‖-‖x j‖))]
  refine (sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cell i j).trans ?_
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,
             card_univ,nsmul_eq_mul,← mul_sum]
  exact le_of_eq (by ring)

theorem centered {a b q : Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hp : ∑ ω, p ω = 1) (ha : ∑ ω, p ω*a ω = α)
    (hb : ∑ ω, p ω*b ω = α) (hq : ∀ ω, q ω = a ω*b ω) :
    (∑ ω, p ω * (a ω / α - 1) * (b ω / α - 1)) =
      (∑ ω, p ω*q ω) / α^2 - 1 := by
  have h (ω : Ω) : p ω * (a ω / α - 1) * (b ω / α - 1) =
      p ω*q ω/α^2-p ω*a ω/α-p ω*b ω/α+p ω := by
    rw [hq]
    field_simp
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_div,← sum_div,← sum_div,
      ha,hb,hp,div_self hα.ne']
  ring

#print axioms expand
#print axioms exact_pairwise
#print axioms sparse_pairwise
#print axioms centered
end
end MIPStar.Connes.Dinur.Sampling
