module

public import Connes.MatrixSupport.Spectral
public import Connes.Gauge.Tail
public import Connes.Gauge.Kadison
public import Connes.Refine.Variance
public import Connes.Moment.Channel
public import Connes.GyzInterface

/-! Signed clipping for the mixed distance hypothesis. -/

@[expose] public section
namespace MIPStar.Connes.Gauge
open MIPStar.Connes.MatrixSupport

open AltPort
open Refine (Channel)
open Moment (tail)
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β) {X : CMatrix d}

theorem forward : Preserves c.F := ⟨c.unital,c.pos,c.trace⟩
theorem reverse : Preserves c.T := ⟨c.unital',c.pos',c.trace'⟩
theorem symmetric : Preserves c.symm := ⟨c.symm_one,fun _ h => c.symm_pos h,c.symm_trace⟩

theorem weak (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X-c.F X)^2 ≤ 2*1024^2 * matrixCoordinateEnergy U X + 2*β^2 := by
  have h := c.defect.distance X hx
  rw [Refine.gap_inverse] at h
  have he := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
  linarith only [he,sq_nonneg (1024 * Real.sqrt (matrixCoordinateEnergy U X) - β),
    Real.sq_sqrt (matrixCoordinateEnergy_nonneg U X)]

theorem strong (hx : IsSelfAdjoint X) :
    hsNorm (X-c.F X)^2 ≤ 4*hsNorm X^2 := by
  have hh := (forward c).hs hx
  have ht := hsNorm_add_le X (-c.F X)
  rw [hsNorm_neg,← sub_eq_add_neg] at ht
  have hl : hsNorm (X-c.F X) ≤ 2 * hsNorm X := by linarith only [ht,hh]
  exact (pow_le_pow_left₀ (hsNorm_nonneg _) hl 2).trans_eq (by ring)

theorem clip (hx : IsSelfAdjoint X) :
    hsNorm (X-c.F X)^2 ≤
      2^22 * matrixCoordinateEnergy U X + 4*β^2 + 8*hsNorm (tail X)^2 := by
  let Y := cfc (realNormClamp 1) X
  have he : Y + tail X = X := by unfold Y tail; abel
  have ht := hsNorm_add_sq_le_two (Y-c.F Y) (tail X-c.F (tail X))
  rw [sub_add_sub_comm,←map_add,he] at ht
  have hy : matrixOpNorm Y ≤ 1 := norm_cfc_le zero_le_one
    (fun t _ => realNormClamp_norm_le _ zero_le_one t)
  have hb : matrixCoordinateEnergy U Y ≤ matrixCoordinateEnergy U X :=
    matrixCoordinateEnergy_normClamp_le U 1 hx.isHermitian
  have hs := strong c (X := tail X) (hx.sub IsSelfAdjoint.cfc)
  linarith only [ht,hb,hs,weak c Y hy]

theorem clip_scaled (hx : IsSelfAdjoint X) (t : ℝ) :
    t^2 * hsNorm (X-c.F X)^2 ≤ 2^22 * (t^2 * matrixCoordinateEnergy U X) +
      4*β^2 + 8*hsNorm (tail (t • X))^2 := by
  have hs : IsSelfAdjoint (t • X) := by
    change star (t • X) = _
    rw [star_smul,star_trivial,hx.star_eq]
  have ht := clip c hs
  have he : c.F (t • X) = t • c.F X := by rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  rwa [he,←smul_sub,hsNorm_real_smul,mul_pow,sq_abs,Moment.energy_smul] at ht

end MIPStar.Connes.Gauge
