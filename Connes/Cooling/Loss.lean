import Connes.MatrixSupport.Trace
import Connes.Climb.Parameters
import Connes.Ramp.Round
import Connes.Radius.Coverage

/-! Transport the half-identity deficit through the forward channel,
then charge the positive part of the cut error to its actual variance. -/
namespace MIPStar.Connes.Cooling
open MIPStar.Connes.MatrixSupport

open AltPort
open Radius (trace_cut)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β m t : ℝ}
variable {X : CMatrix d}

theorem preserved (c : Channel U β) (hx : IsSelfAdjoint X) :
    (normalizedTrace (c.F X)⁺).re ≤ (normalizedTrace X⁺).re := by
  have hl : X ≤ X⁺ :=
    (CFC.posPart_sub_negPart X hx).symm.le.trans (sub_le_self _ (CFC.negPart_nonneg X))
  have hy := c.pos _ (CFC.posPart_nonneg X)
  have hp := (Gauge.Preserves.mk c.unital (fun _ h => c.pos _ h)
    c.trace).selfadjoint hx
  have hh := normalizedTrace_posPart_mono hp hy.isSelfAdjoint (show c.F X ≤ c.F X⁺ by
    have h := c.pos _ (sub_nonneg.mpr hl)
    rwa [map_sub,sub_nonneg] at h)
  rwa [(CFC.posPart_eq_self _).mpr hy,c.trace] at hh

theorem common (c : Channel U β) (P : Fin n → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hm : 0 < m) (ht : t ≤ 1-m) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, matrixSpectralCut (c.F (P i)) t : CMatrix d)⁺).re ≤
      (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i : CMatrix d)⁺).re + m⁻¹ * (∑ i, Pulse.variance (c.F (P i))) := by
  let Q := fun i => matrixSpectralCut (c.F (P i)) t
  let R := fun i => c.F (P i) - Q i
  let Y := (1/2:ℝ) • (1:CMatrix d) - ∑ i, P i
  have hy : IsSelfAdjoint Y := by
    unfold Y
    exact (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (zero_le_one : (0:CMatrix d) ≤ 1)).isSelfAdjoint.sub
      (isSelfAdjoint_sum _ fun i _ => (hp i).isSelfAdjoint)
  have hc := (Gauge.Preserves.mk c.unital (fun _ h => c.pos _ h) c.trace).selfadjoint hy
  have hr (i) : IsSelfAdjoint (R i) :=
    (c.pos _ (hp i).nonneg).isSelfAdjoint.sub
      (matrixSpectralCut_isStarProjection (c.pos _ (hp i).nonneg).isSelfAdjoint.isHermitian t).isSelfAdjoint
  have hz : (1/2:ℝ) • (1:CMatrix d) - ∑ i, Q i = c.F Y + ∑ i, R i := by
    unfold R Y
    rw [map_sub,← Complex.coe_smul (1/2:ℝ), map_smul, c.unital,map_sum,Finset.sum_sub_distrib]
    abel
  change (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, Q i : CMatrix d)⁺).re ≤ _
  rw [hz]
  refine (normalizedTrace_posPart_add_le hc (isSelfAdjoint_sum _ fun i _ => hr i)).trans
    (add_le_add (preserved c hy) ((normalizedTrace_posPart_sum_le Finset.univ R (fun i _ => hr i)).trans ?_))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => trace_cut (c.pos _ (hp i).nonneg)
    (Pulse.map_le c (hp i).le_one) hm ht

open Climb (row imageBound)
open Ramp (Round direct)

variable [NeZero d] [NeZero h] {c : Channel U β}
variable {γ ℓ e u : ℝ} {P : Fin n → CMatrix d}

end MIPStar.Connes.Cooling
