import Connes.Dinur.Bridge
import Mathlib.Tactic.Ring

/-! The covariance of a balanced sample, retaining the order of all products. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFiber
open MIPStar.Connes.Dinur.Bridge
open scoped MatrixOrder
open Finset

variable {Ω I ι : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype ι] [DecidableEq ι]
  {p : Ω → ℝ} {r : I → ℝ} {m : Ω → I → ℝ} {a : ℝ}

/-- Center the two moments of a design. -/
theorem covariance (h : Design p r m a) (i j : I) :
    (∑ o, p o * ((m o i - r i) * (m o j - r j))) =
      a * ((if i = j then r i else 0) - r i * r j) := by
  calc
    _ = ∑ o, (p o * (m o i * m o j) - (p o * m o i) * r j
          - (p o * m o j) * r i + p o * (r i * r j)) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
          ← sum_mul, ← sum_mul, ← sum_mul, h.second, h.first, h.first, h.total]
      ring

omit [DecidableEq I] in
private theorem mix_mul_mix (w : I → ℝ) (E : I → Op ι) :
    mix w E * mix w E = ∑ i, ∑ j, (w i * w j) • (E i * E j) := by
  unfold mix
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The noncommutative second moment identity holds before taking any matrix order. -/
theorem variance_eq (h : Design p r m a) (E : I → Op ι) :
    (∑ o, p o • ((mix (m o) E - mix r E) * (mix (m o) E - mix r E))) =
      a • (mix r (fun i => E i * E i) - mix r E * mix r E) := by
  have cent (o : Ω) : mix (m o) E - mix r E = mix (fun i => m o i - r i) E := by
    simp only [mix, sub_smul, sum_sub_distrib]
  calc
    _ = ∑ i, ∑ j, (∑ o, p o * ((m o i - r i) * (m o j - r j))) • (E i * E j) := by
      simp_rw [cent, mix_mul_mix, smul_sum, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp_rw [sum_smul]
    _ = _ := by
      have diag (i : I) :
          ∑ j, (if i = j then r i else 0) • (E i * E j) = r i • (E i * E i) := by
        simp [ite_smul]
      rw [mix_mul_mix]
      have entry (i j : I) :
          (a * ((if i = j then r i else 0) - r i * r j)) • (E i * E j) =
          a • ((if i = j then r i else 0) • (E i * E j) - (r i * r j) • (E i * E j)) := by
        rw [mul_smul, sub_smul]
      simp_rw [covariance h, entry, ← smul_sum, sum_sub_distrib, diag]
      rfl

/-- A positive matrix bounded by the identity bounds its square. -/
theorem effect_sq_le {X : Op ι} (pos : 0 ≤ X) (le : X ≤ 1) : X * X ≤ X := by
  have hc : Commute X (1 - X) := by simp [Commute, SemiconjBy, mul_sub, sub_mul]
  have hn := hc.mul_nonneg pos (sub_nonneg.mpr le)
  rwa [mul_sub, mul_one, sub_nonneg] at hn

/-- A balanced design gives the operator variance estimate for arbitrary effects. -/
theorem variance (h : Design p r m a) (E : I → Op ι)
    (pos : ∀ i, 0 ≤ E i) (le : ∀ i, E i ≤ 1) :
    (∑ o, p o • ((mix (m o) E - mix r E) * (mix (m o) E - mix r E))) ≤
      a • (mix r E - mix r E * mix r E) := by
  rw [variance_eq h]
  apply smul_le_smul_of_nonneg_left _ h.nn
  refine sub_le_sub ?_ le_rfl
  exact sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (effect_sq_le (pos i) (le i)) (h.base i)

#print axioms covariance
#print axioms variance_eq
#print axioms variance

end MIPStar.Connes.Dinur.BridgeFiber
