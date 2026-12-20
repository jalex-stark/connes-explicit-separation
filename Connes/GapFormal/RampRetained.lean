import Connes.GapFormal.RampIdentityUse
import Connes.GapFormal.RampSecantTrace
import Connes.GapFormal.RampDigest

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The exact retained
integral lies between the quadratic score and every static estimate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}

open intervalIntegral

/-- The integrated lower bound of eq:scalederivative, with both linear and
quadratic terms and the actual four-piece penalty in the trace. -/
theorem retained_average (m : Path G Z) (z : Regular Z) :
    IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, volumeWeight u * score (G u)) ≤
      ∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u) := by
  have r : IntervalIntegrable (fun u => volumeWeight u * reward (m.pos u))
      MeasureTheory.volume 0 1 :=
    (cutoff_terms m z retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero).1
  have s := (path_score m).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have c : IntervalIntegrable
      (fun u => volumeWeight u * (score (G u) - reward (m.pos u))) MeasureTheory.volume 0 1 := by
    simp_rw [mul_sub]
    exact s.sub r
  have k := integrate_regular m z (fun u => score (G u) - reward (m.pos u)) c
    (fun _ _ => le_rfl)
  simp_rw [mul_sub] at k
  rw [integral_sub s r] at k
  exact ⟨r,sub_nonpos.mp k⟩

/-- The retained estimate passes to any integrable cost above the same penalty.
This is the application of eq:scalederivative to the actual line scan. -/
theorem retained_cost (m : Path G Z) (z : Regular Z) (ψ : ℝ → ℝ)
    (c : IntervalIntegrable (fun u => volumeWeight u * ψ u) MeasureTheory.volume 0 1)
    (r : ∀ u ∈ Icc (0:ℝ) 1, reward (m.pos u) ≤ ψ u) :
    (∫ u in (0:ℝ)..1, volumeWeight u * (score (G u) - ψ u)) ≤ 0 := by
  obtain ⟨v,k⟩ := secant_trace m z
  simp_rw [mul_sub]
  rw [integral_sub ((path_score m).intervalIntegrable 0 1) c,sub_nonpos]
  exact k.trans (integral_mono_on zero_le_one v c fun u hu =>
    mul_le_mul_of_nonneg_left (r u hu) (weight_nn hu))

#print axioms retained_average
#print axioms retained_cost
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
