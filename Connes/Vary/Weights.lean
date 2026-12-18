module

public import Connes.MatrixSupport.Variation
public import Connes.Gauge.Bills
public import Connes.Vary.Weighted

/-!
# The finite reversible chain in an eigenbasis

Each edge weight is half the trace pairing of one rank-one projection
with the symmetric channel applied to the other. Its Dirichlet form
agrees exactly with the channel variance on the diagonal algebra.
-/

@[expose] public section
namespace MIPStar.Connes.Vary
open MIPStar.Connes.MatrixSupport

open AltPort Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β) (V : UnitaryMatrix d)

noncomputable def edge (i j : Fin d) :=
  (normalizedTrace (face V i * c.symm (face V j))).re / 2

theorem nonneg (i j : Fin d) : 0 ≤ edge c V i j :=
  div_nonneg (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ (proj V i).nonneg
    (c.symm_pos (proj V j).nonneg))).1 (by norm_num)

theorem flip (i j : Fin d) : edge c V i j = edge c V j i := by rw [edge,edge,c.symm_flip]

theorem row (i : Fin d) : (∑ j, edge c V i j) = (2 / d)/4 := by
  unfold edge
  rw [←Finset.sum_div,←Complex.re_sum,←normalizedTrace_sum,←Finset.mul_sum,
    ←map_sum,total,c.symm_one,mul_one,trace_face]
  ring

theorem column (j : Fin d) : (∑ i, edge c V i j) = (2 / d)/4 := by
  simpa only [flip c V j] using row c V j

theorem trace (a : Fin d → ℝ) :
    (normalizedTrace (combine V a)).re = 1/(d:ℝ) * ∑ i, a i := by
  simp only [combine,normalizedTrace_sum,Complex.re_sum,normalizedTrace_real_smul,trace_face,
    ←Finset.sum_mul]
  ring

theorem functional (a : Fin d → ℝ) (k : CMatrix d →ₗ[ℝ] ℝ) :
    k (combine V a) = ∑ i, k (face V i) * a i := by
  simp only [combine,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem pairing (a : Fin d → ℝ) :
    (normalizedTrace (combine V a * c.symm (combine V a))).re =
      ∑ i, ∑ j, 2 * edge c V i j * a i * a j := by
  rw [map_combine]
  simp only [combine,Finset.sum_mul,Finset.mul_sum,normalizedTrace_sum,Complex.re_sum,
    smul_mul_assoc,mul_smul_comm,normalizedTrace_real_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold edge
  rw [c.symm_flip (face V j) (face V i)]
  ring

theorem form (a : Fin d → ℝ) :
    finiteWeightedEnergy (edge c V) a = c.variance (combine V a) := by
  rw [Channel.variance,pairing,combine_sq,trace]
  have h₁ : (∑ i, ∑ j, edge c V i j * a i^2) =
      ((2/(d:ℝ))/4) * ∑ i, a i^2 := by simp only [←Finset.sum_mul,row,←Finset.mul_sum]
  have h₂ : (∑ i, ∑ j, edge c V i j * a j^2) =
      ((2/(d:ℝ))/4) * ∑ i, a i^2 := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,column,←Finset.mul_sum]
  have he (i j : Fin d) : edge c V i j * (a j - a i)^2 =
      edge c V i j * a i^2 + edge c V i j * a j^2 - 2 * edge c V i j * a i * a j := by ring
  simp only [finiteWeightedEnergy,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h₁,h₂]
  ring

end MIPStar.Connes.Vary
