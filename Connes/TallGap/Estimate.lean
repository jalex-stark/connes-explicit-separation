import Connes.MatrixSupport.Spectral
import Connes.Gauge.Control
import Connes.Pulse.Profile

/-! Clip the signed test as in Gauge, keeping the strong coefficient
of the actual channel. Use unequal Young coefficients for the three
terms. The resulting positive charge opens the half-rank argument. -/
namespace MIPStar.Connes.TallGap
open MIPStar.Connes.MatrixSupport

open AltPort
open Gauge (tail_sum)
open Moment (tail)
open Refine (Channel)
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {X : CMatrix d} {ι : Type} [Fintype ι]

theorem clip (f : Pulse.Profile c) (hx : IsSelfAdjoint X) :
    hsNorm (X-c.F X)^2 ≤
      73728 * matrixCoordinateEnergy U X + 18*β^2 + 72*hsNorm (tail X)^2 := by
  let Y := cfc (realNormClamp 1) X
  have he : Y + tail X = X := by unfold Y tail; abel
  have ht := hsNorm_add_le (Y-c.F Y) (tail X-c.F (tail X))
  rw [sub_add_sub_comm,←map_add,he] at ht
  have hy : matrixOpNorm Y ≤ 1 := norm_cfc_le zero_le_one
    (fun t _ => realNormClamp_norm_le _ zero_le_one t)
  have hb : matrixCoordinateEnergy U Y ≤ matrixCoordinateEnergy U X :=
    matrixCoordinateEnergy_normClamp_le U 1 hx.isHermitian
  have h := f.sharp.distance Y hy
  have hk : (Real.sqrt ((1/2 : ℝ)^16))⁻¹ = 256 := by
    rw [show (1/2 : ℝ)^16 = (1/256)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hk] at h
  have hs := Gauge.strong c (X := tail X) (hx.sub IsSelfAdjoint.cfc)
  have hq := pow_le_pow_left₀ (hsNorm_nonneg _) (ht.trans (add_le_add h le_rfl)) 2
  have hu := sq_nonneg (256*Real.sqrt (matrixCoordinateEnergy U Y) -
    8*(β+hsNorm (tail X-c.F (tail X))))
  linarith only [hq,hu,sq_nonneg (β-hsNorm (tail X-c.F (tail X))),
    Real.sq_sqrt (matrixCoordinateEnergy_nonneg U Y),hs,hb]

theorem clip_scaled (f : Pulse.Profile c) (hx : IsSelfAdjoint X) (t : ℝ) :
    t^2 * hsNorm (X-c.F X)^2 ≤ 73728 * (t^2 * matrixCoordinateEnergy U X) +
      18*β^2 + 72*hsNorm (tail (t • X))^2 := by
  have hs : IsSelfAdjoint (t • X) := by
    change star (t • X) = _
    rw [star_smul,star_trivial,hx.star_eq]
  have ht := clip f hs
  have he : c.F (t • X) = t • c.F X := by rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  rwa [he,←smul_sub,hsNorm_real_smul,mul_pow,sq_abs,Moment.energy_smul] at ht

variable (c)

noncomputable def error (X : CMatrix d) :=
  hsNorm (X-c.F X)^2 - 73728 * matrixCoordinateEnergy U X - (1/2:ℝ)^32 * hsNorm X^2

theorem error_scale (X : CMatrix d) (t : ℝ) : error c (t • X) = t^2 * error c X := by
  have he : c.F (t • X) = t • c.F X := by rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [error,error,he,←smul_sub,hsNorm_real_smul,hsNorm_real_smul,mul_pow,mul_pow,sq_abs,
    Moment.energy_smul]
  ring

private theorem arithmetic {N s e u w x : ℝ} (hN : 0 < N) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (h : ((1/2:ℝ)^18)^2 * (N*s) ≤ 73728 * (((1/2:ℝ)^18)^2 * (N*e)) + 18*(N*w) + 72*u)
    (k : u ≤ N * (3*((1/2:ℝ)^18)^4/16) * x) :
    s-73728*e-(1/2:ℝ)^32*x ≤ 2^41*w := by
  apply le_of_mul_le_mul_left _ hN
  linarith only [h,k,mul_nonneg hN.le hw,mul_nonneg hN.le hx]

variable {c} [NeZero d]

theorem estimate (f : Pulse.Profile c) (X : ι → CMatrix d) (hx : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) : (∑ i, error c (X i)) ≤ 2^41*β^2 := by
  classical
  let r := (1/2:ℝ)^18
  let N : ℝ := Fintype.card (ι → Bool)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have ht := Finset.sum_le_sum (s := Finset.univ) fun ε _ =>
    clip_scaled f (Moment.self_adjoint hx ε) r
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at ht
  rw [←Fintype.card_mul_expect (fun ε => hsNorm
        (finiteSignSum X ε - c.F (finiteSignSum X ε))^2),
    matrixSignSum_expect_defect_sq,←Fintype.card_mul_expect
      (fun ε => matrixCoordinateEnergy U (finiteSignSum X ε)),matrixSignSum_expect_energy] at ht
  unfold error
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact arithmetic hn (sq_nonneg β) (Finset.sum_nonneg fun i _ => sq_nonneg (hsNorm (X i))) ht
    (tail_sum hx hu r)

theorem error_family (f : Pulse.Profile c) : Charge.Family (fun X => 0 ≤ X) (error c) (2^41*β^2) :=
  ⟨le_rfl,fun _ h => h,fun _ _ h t => smul_nonneg t h,error_scale c,
    fun X h => estimate f X (fun i => (h i).isSelfAdjoint)⟩

end MIPStar.Connes.TallGap
