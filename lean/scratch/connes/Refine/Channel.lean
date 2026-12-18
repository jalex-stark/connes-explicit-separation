module

public import scratch.connes.Refine.Interface
public import scratch.connes.AltPort.MatrixResolventEndpoint
public import scratch.connes.SmoothCover.Signs
public import scratch.connes.SmoothCover.Energy
public import scratch.connes.SmoothCover.Leakage
public import scratch.connes.SmoothCover.Mass

/-!
# The trace-adjoint composition

The original map F will come from Crown.Ready, with trace dual T
constructed by TraceDual.Final. Positivity, unitality and trace
preservation suffice on the dual side. We need the pairing explicitly
because the original smoother need not be self-adjoint.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {b : ℝ}

structure Channel (U : Fin h → UnitaryMatrix d) (b : ℝ) where
  F : CMatrix d →ₗ[ℂ] CMatrix d
  T : CMatrix d →ₗ[ℂ] CMatrix d
  pairing : ∀ X Y, normalizedTrace (X * F Y) = normalizedTrace (T X * Y)
  unital : F 1 = 1
  unital' : T 1 = 1
  trace : ∀ X, normalizedTrace (F X) = normalizedTrace X
  trace' : ∀ X, normalizedTrace (T X) = normalizedTrace X
  pos : ∀ X, 0 ≤ X → 0 ≤ F X
  pos' : ∀ X, 0 ≤ X → 0 ≤ T X
  defect : FiniteUCPDefectControl U F Cover.kappa b

namespace Channel

variable (a : Channel U b)

noncomputable def symm : CMatrix d →ₗ[ℂ] CMatrix d := a.F.comp a.T

theorem symm_apply (X : CMatrix d) : a.symm X = a.F (a.T X) := rfl

theorem symm_one : a.symm 1 = 1 := by rw [symm_apply, a.unital', a.unital]

theorem symm_pos {X : CMatrix d} (hx : 0 ≤ X) : 0 ≤ a.symm X :=
  a.pos _ (a.pos' _ hx)

theorem symm_trace (X : CMatrix d) : normalizedTrace (a.symm X) = normalizedTrace X :=
  (a.trace _).trans (a.trace' X)

theorem symm_flip (X Y : CMatrix d) :
    normalizedTrace (X * a.symm Y) = normalizedTrace (Y * a.symm X) := by
  rw [symm_apply, symm_apply, a.pairing, a.pairing, normalizedTrace_mul_comm (a.T X)]

theorem symm_mono {X Y : CMatrix d} (hxy : X ≤ Y) : a.symm X ≤ a.symm Y := by
  have hp := a.symm_pos (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at hp

theorem symm_le_one {X : CMatrix d} (hx : X ≤ 1) : a.symm X ≤ 1 :=
  (a.symm_mono hx).trans a.symm_one.le

/-- A uniform sign argument for effects dominated in sum by r times the identity. -/
theorem energy_bound [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i) {r : ℝ} (hr : 0 < r)
    (hx : (∑ i, X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (a.symm (X i))) ≤ (r * b)^2 := by
  let Y := fun i => (r⁻¹ : ℝ) • a.T (X i)
  have hy : ∀ i, 0 ≤ Y i := fun i => smul_nonneg (inv_nonneg.mpr hr.le) (a.pos' _ (hp i))
  have hs : (∑ i, Y i) ≤ 1 := by
    have ht := a.pos' _ (sub_nonneg.mpr hx)
    rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul, a.unital',
      map_sum, sub_nonneg] at ht
    have hh := smul_le_smul_of_nonneg_left ht (inv_nonneg.mpr hr.le)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hh
    rw [show (∑ i, Y i) = (r⁻¹ : ℝ) • ∑ i, a.T (X i) by rw [Finset.smul_sum]]
    exact hh
  have he := (SmoothCover.smooth_effects U a.F a.defect Y hy hs).1
  have hh (i : ι) : a.symm (X i) = r • a.F (Y i) := by
    rw [symm_apply]
    unfold Y
    rw [← Complex.coe_smul, ← map_smul, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul]
  have hk (X : CMatrix d) :
      matrixCoordinateEnergy U (r • X) = r^2 * matrixCoordinateEnergy U X := by
    unfold matrixCoordinateEnergy
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hsNorm_real_smul, abs_of_pos hr, mul_pow]
  simp_rw [hh, hk, ← Finset.mul_sum, mul_pow]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Channel
end MIPStar.Connes.Refine
