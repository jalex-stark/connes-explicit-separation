module

public import Connes.OnePull.Near
public import Connes.FoldBack.Plain
public import Connes.Cooling.Loss
public import Connes.Ramp.Round
public import Connes.Climb.Parameters
public import Connes.HalfStack.Stage
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.FaceTest.Distance

@[expose] public section
/-! Recover all the required column hypotheses from a single propagated order. -/
namespace MIPStar.Connes.OnePull
open ThomGame.Analysis Ramp
open Refine (Channel)
open Aperture (Seed)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β M e γ ν D : ℝ}
variable {c : Channel U β} {s : Seed c n γ ν}

theorem forward (c : Channel U β) (j : ℕ) : Gauge.Preserves (up c j) := by
  induction j with
  | zero => exact Gauge.symmetric c
  | succ j ih =>
    refine ⟨?_,fun _ h => c.pos _ (ih.pos _ h),fun X => (c.trace _).trans (ih.trace X)⟩
    rw [up,LinearMap.comp_apply,ih.unit,c.unital]

structure Stage (s : Seed c n γ ν) (j : ℕ) (M e : ℝ) where
  P : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (P i)
  energy : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e
  coverage : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, P i : CMatrix d)⁺).re ≤ missing j * γ
  nonneg : 0 ≤ M
  small : 1 ≤ (1-2*M)*growth j
  propagated : ∀ i, (1-2*M) • P i ≤ up c j (s.Q i)

namespace Stage
variable (r : Stage s j M e)

include r in
theorem edge : 0 < 1-2*M := by
  have ht := r.small
  exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one ht) (growth_pos j).le

theorem mass (i : Fin n) :
    (normalizedTrace (r.P i)).re ≤ growth j * (normalizedTrace (s.Q i)).re := by
  have h := normalizedTrace_re_mono (r.propagated i)
  rw [normalizedTrace_real_smul,(forward c j).trace] at h
  apply le_of_mul_le_mul_left _ r.edge
  rw [←mul_assoc]
  exact h.trans (le_mul_of_one_le_left
    (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ (s.proj i).nonneg)).1 r.small)

theorem bound (hg : 0 < γ) :
    (∑ i, r.P i) ≤ (growth j * (9/16*γ⁻¹)) • (1 : CMatrix d) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => r.propagated i
  rw [← Finset.smul_sum,←map_sum] at h
  have hl := (forward c j).pos _ (sub_nonneg.mpr s.bound)
  rw [map_sub,sub_nonneg,←Complex.coe_smul,map_smul,Complex.coe_smul,(forward c j).unit] at hl
  have hs : 9/16*γ⁻¹ ≤ (1-2*M) * (growth j * (9/16*γ⁻¹)) := by
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) r.small
  have hn := (h.trans hl).trans (smul_le_smul_of_nonneg_right hs zero_le_one)
  rw [mul_smul] at hn
  have ht := smul_le_smul_of_nonneg_left hn (inv_nonneg.mpr r.edge.le)
  rwa [inv_smul_smul₀ r.edge.ne',inv_smul_smul₀ r.edge.ne'] at ht

def column (hg : 0 < γ) : HalfStack.Stage s j 1 e :=
  ⟨r.P,r.proj,r.mass,r.bound hg,r.energy,r.coverage,
    fun i => back c j (s.Q i),fun i _ hx => back_pos c j (s.proj i) hx,
    fun i _ hx => back_le c j (s.proj i) hx,
    fun i _ hx => back_trace c j (s.proj i) hx,by
      intro i X p hp hx _ ht
      have hl := normalizedTrace_mul_re_mono hx (c.symm_le_one (c.symm_le_one hp.le_one))
      rw [mul_one,normalizedTrace_mul_comm X] at hl
      have hz := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hp.nonneg
        (c.symm_pos (back_pos c j (s.proj i) hx)))).1
      have hk : 0 ≤ (j:ℝ) * (hsNorm p * defect c p) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
      exact le_trans (sub_nonpos.mpr ((sub_nonpos.mpr
        (by rw [one_mul]; exact hl.trans ht)).trans hk)) hz⟩

end Stage
end
end MIPStar.Connes.OnePull
