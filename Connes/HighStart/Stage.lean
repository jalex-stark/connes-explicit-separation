module

public import Connes.OnePull.Stage
public import Connes.FaceTest.Integral
public import Connes.Aperture.Probe
public import Connes.SixRepair.Rate
public import Connes.Layered.Exclusion
public import Connes.Layered.Dilute
public import Connes.Pulse.Family
public import Connes.Pulse.Rounding
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.Survey.Marker
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.Wide.Terminal
public import Connes.Wide.Path
public import Connes.RootCover.Energy
public import Connes.Wide.Endpoint
public import Connes.FaceTest.Distance
public import Connes.TallGap.Stacked
public import Connes.Pulse.Pair
public import Connes.CommonCut.Excess
public import Connes.CommonCut.Reserve

@[expose] public section
/-! A fixed final growth budget with a variable half-coverage bound. -/
namespace MIPStar.Connes.HighStart
open ThomGame.Analysis Ramp
open OnePull (up forward)
open Refine (Channel)
open Aperture (Seed)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β M e C γ D : ℝ}
variable {c : Channel U β} {s : Seed c n γ 3}

structure Stage (s : Seed c n γ 3) (j : ℕ) (M e C : ℝ) where
  P : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (P i)
  energy : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e
  coverage : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i : CMatrix d)⁺).re ≤ C
  nonneg : 0 ≤ M
  small : 1 ≤ (1-2*M)*growth 7
  propagated : ∀ i, (1-2*M) • P i ≤ up c j (s.Q i)

namespace Stage
variable (r : Stage s j M e C)

include r in
theorem edge : 0 < 1-2*M := by
  have ht := r.small
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one ht) (growth_pos 7).le

theorem bound (hg : 0 < γ) :
    (∑ i, r.P i) ≤ (growth 7 * (9/16*γ⁻¹)) • (1 : CMatrix d) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => r.propagated i
  rw [← Finset.smul_sum,←map_sum] at h
  have hl := (forward c j).pos _ (sub_nonneg.mpr s.bound)
  rw [map_sub,sub_nonneg,←Complex.coe_smul,map_smul,Complex.coe_smul,(forward c j).unit] at hl
  have hs : 9/16*γ⁻¹ ≤ (1-2*M) * (growth 7 * (9/16*γ⁻¹)) := by
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) r.small
  have hn := (h.trans hl).trans (smul_le_smul_of_nonneg_right hs zero_le_one)
  rw [mul_smul] at hn
  have ht := smul_le_smul_of_nonneg_left hn (inv_nonneg.mpr r.edge.le)
  rwa [inv_smul_smul₀ r.edge.ne',inv_smul_smul₀ r.edge.ne'] at ht

theorem row (hg : 0 < γ) :
    (∑ i, r.P i) ≤ Climb.row γ • (1 : CMatrix d) := by
  apply (r.bound hg).trans
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [growth]) (inv_nonneg.mpr hg.le)

def done (r : Stage s 7 M e C) (hc : C ≤ missing 7 * γ) : OnePull.Stage s 7 M e :=
  ⟨r.P,r.proj,r.energy,r.coverage.trans hc,r.nonneg,r.small,r.propagated⟩

end Stage
end
end MIPStar.Connes.HighStart
