module

public import Connes.MatrixSupport.Variation
public import Connes.Vary.Weights
public import Connes.Charge.Aggregate

/-! All positive spectral levels of a squared half-rank test still
lie in its ambient projection and have at most its rank. -/

@[expose] public section
namespace MIPStar.Connes.Vary
open MIPStar.Connes.MatrixSupport

open AltPort Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ} {X P : CMatrix d}
variable {c : Channel U β} {K : CMatrix d →ₗ[ℝ] ℝ} {s : ℝ}

noncomputable def level (X : CMatrix d) (s : ℝ) :=
  cfc (fun x : ℝ => spectralStep s (x^2)) X

theorem level_proj (X : CMatrix d) (s : ℝ) : IsStarProjection (level X s) := by
  refine ⟨?_,IsSelfAdjoint.cfc⟩
  change level X s * level X s = level X s
  unfold level
  rw [←cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _)
    (X.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  simp only [spectralStep]
  split_ifs <;> norm_num

theorem level_support (hp : IsStarProjection P) (hx : Charge.Test P X) (hs : 0 < s) :
    level X s ≤ P := by
  have he := congrArg star hx.2.1
  rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq,hx.1.isSelfAdjoint.star_eq] at he
  refine le_trans ?_ (matrixRealSupport_le_projection hx.1.isSelfAdjoint.isHermitian hp he)
  unfold level matrixRealSupport
  apply cfc_mono _ (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)
  intro x _
  by_cases hz : x = 0
  · simp [hz,spectralStep,not_le.mpr hs]
  simp only [if_neg hz,spectralStep]
  split_ifs <;> norm_num

theorem level_rank (hx : Charge.Test P X) (hs : 0 < s) :
    2*(level X s).rank ≤ P.rank := by
  have hz : spectralStep s ((0:ℝ)^2) = 0 := by simp [spectralStep,not_le.mpr hs]
  have hh := matrix_cfc_rank_le hx.1.isSelfAdjoint.isHermitian
    (fun x => spectralStep s (x^2)) hz
  exact (Nat.mul_le_mul_left _ hh).trans hx.2.2

def Expands (c : Channel U β) (P : CMatrix d) (K : CMatrix d →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : CMatrix d, IsStarProjection p → p ≤ P → 2*p.rank ≤ P.rank →
    1/80 * (normalizedTrace p).re ≤ c.variance p + K p

theorem levels (hp : IsStarProjection P) (hx : Charge.Test P X)
    (he : Expands c P K) (s : ℝ) (hs : 0 < s) :
    let V := hx.1.isSelfAdjoint.isHermitian.eigenvectorUnitary
    let a := hx.1.isSelfAdjoint.isHermitian.eigenvalues
    1/160 * (2/d) * (∑ i, spectralStep s (a i ^ 2)) ≤
      finiteWeightedEnergy (edge c V) (fun i => spectralStep s (a i ^ 2)) +
        ∑ i, K (face V i) * spectralStep s (a i ^ 2) := by
  have hh := he (level X s) (level_proj X s) (level_support hp hx hs) (level_rank hx hs)
  unfold level at hh
  rw [Gauge.cfc_eq hx.1.isSelfAdjoint,trace,←form,functional] at hh
  refine le_trans ?_ hh
  exact le_of_eq (by ring)

end MIPStar.Connes.Vary
