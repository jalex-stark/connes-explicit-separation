module

public import Connes.Gauge.Clip
public import Connes.Charge.Cone

/-!
# Uniform covariance bounds

Clipping the signed sum at scale 2⁻¹⁸ costs a relative tolerance
of at most 2⁻³⁴. Both additive errors are quadratic in β.
-/

@[expose] public section
namespace MIPStar.Connes.Gauge

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β) {ι : Type} [Fintype ι]

noncomputable def error (X : CMatrix d) :=
  hsNorm (X-c.F X)^2 - 2^22 * matrixCoordinateEnergy U X - (1/2:ℝ)^34 * hsNorm X^2

theorem error_scale (X : CMatrix d) (t : ℝ) : error c (t • X) = t^2 * error c X := by
  have he : c.F (t • X) = t • c.F X := by rw [←Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [error,error,he,←smul_sub,hsNorm_real_smul,hsNorm_real_smul,mul_pow,mul_pow,sq_abs,
    Moment.energy_smul]
  ring

private theorem arithmetic {N s e u w x : ℝ} (hN : 0 < N) (hx : 0 ≤ x)
    (h : ((1/2:ℝ)^18)^2 * (N*s) ≤ 2^22 * (((1/2:ℝ)^18)^2 * (N*e)) + 4*(N*w) + 8*u)
    (k : u ≤ N * (3*((1/2:ℝ)^18)^4/16) * x) :
    s-2^22*e-(1/2:ℝ)^34*x ≤ 2^38*w := by
  apply le_of_mul_le_mul_left _ hN
  linarith only [h,k,mul_nonneg hN.le hx]

variable [NeZero d]

theorem estimate (X : ι → CMatrix d) (hx : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) : (∑ i, error c (X i)) ≤ 2^38*β^2 := by
  classical
  let r := (1/2:ℝ)^18
  let N : ℝ := Fintype.card (ι → Bool)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have ht := Finset.sum_le_sum (s := Finset.univ) fun ε _ =>
    clip_scaled c (Moment.self_adjoint hx ε) r
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at ht
  rw [←Fintype.card_mul_expect (fun ε => hsNorm
        (finiteSignSum X ε - c.F (finiteSignSum X ε))^2),
    matrixSignSum_expect_defect_sq,←Fintype.card_mul_expect
      (fun ε => matrixCoordinateEnergy U (finiteSignSum X ε)),matrixSignSum_expect_energy] at ht
  unfold error
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact arithmetic hn (Finset.sum_nonneg fun i _ => sq_nonneg (hsNorm (X i))) ht
    (tail_sum hx hu r)

theorem error_family : Charge.Family (fun X => 0 ≤ X) (error c) (2^38*β^2) :=
  ⟨le_rfl,fun _ h => h,fun _ _ h t => smul_nonneg t h,error_scale c,
    fun X h => estimate c X (fun i => (h i).isSelfAdjoint)⟩

theorem energy_family [NeZero h] :
    Charge.Family (fun X => 0 ≤ X) (fun X => matrixCoordinateEnergy U (c.F X)) (16/5*β^2) := by
  refine ⟨le_rfl,fun _ h => h,fun _ _ h t => smul_nonneg t h,?_,?_⟩
  · intro X t
    rw [←Complex.coe_smul,map_smul,Complex.coe_smul,Moment.energy_smul]
  · intro I inst X hx hs
    have he : Moment.Small U c.F (β^2) :=
      fun A _ hA => (Real.sqrt_le_iff.mp (c.defect.energy A hA)).2
    exact Moment.uniform he X (fun i => (hx i).isSelfAdjoint) hs

end MIPStar.Connes.Gauge
