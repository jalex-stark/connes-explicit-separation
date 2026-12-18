module

public import Connes.GyzInterface

/-! Uniform finite-family estimates, starting with an unspecified
bound on the Hilbert–Schmidt operator norm. -/

@[expose] public section
namespace MIPStar.Connes.Moment

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

universe u

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {T : CMatrix d →ₗ[ℂ] CMatrix d}
variable {r B : ℝ} {ι : Type u} [Fintype ι]

def Bound (U : Fin h → UnitaryMatrix d) (T : CMatrix d →ₗ[ℂ] CMatrix d) (B : ℝ) : Prop :=
  ∀ {ι : Type u} [Fintype ι] (X : ι → CMatrix d), (∀ i, IsSelfAdjoint (X i)) →
    (∑ i, X i * X i) ≤ 1 → (∑ i, matrixCoordinateEnergy U (T (X i))) ≤ B

theorem energy_smul (U : Fin h → UnitaryMatrix d) (r : ℝ) (X : CMatrix d) :
    matrixCoordinateEnergy U (r • X) = r^2 * matrixCoordinateEnergy U X := by
  unfold matrixCoordinateEnergy
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hsNorm_real_smul, mul_pow,sq_abs]

theorem Bound.scale (g : Bound.{u} U T B) (X : ι → CMatrix d)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hr : 0 < r)
    (hs : (∑ i, X i * X i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (T (X i))) ≤ r*B := by
  let t := (Real.sqrt r)⁻¹
  have ht : t^2 = r⁻¹ := by unfold t; rw [inv_pow, Real.sq_sqrt hr.le]
  have hu : (∑ i, (t • X i) * (t • X i)) ≤ 1 := by
    have hi := smul_le_smul_of_nonneg_left hs (inv_nonneg.mpr hr.le)
    rw [inv_smul_smul₀ hr.ne'] at hi
    simpa only [smul_mul_assoc,mul_smul_comm,smul_smul,show t*t = r⁻¹ by rwa [←pow_two],←Finset.smul_sum] using hi
  have hh := g (fun i => t • X i) (fun i => by
    change star (t • X i) = t • X i
    rw [star_smul,star_trivial,(hx i).star_eq]) hu
  have hT (A : CMatrix d) : T (t • A) = t • T A := by
    rw [← Complex.coe_smul,map_smul, Complex.coe_smul]
  simp only [hT,energy_smul,ht,←Finset.mul_sum] at hh
  exact (inv_mul_le_iff₀ hr).mp hh

variable [NeZero d] [NeZero h]

theorem initial (U : Fin h → UnitaryMatrix d) (T : CMatrix d →ₗ[ℂ] CMatrix d) :
    Bound.{u} U T (‖matrixMapHilbert T‖^2) := by
  intro ι _ X hx hs
  have ht := normalizedTrace_re_mono hs
  rw [normalizedTrace_one,Complex.one_re,normalizedTrace_sum,Complex.re_sum] at ht
  have hi (i : ι) : matrixCoordinateEnergy U (T (X i)) ≤
      ‖matrixMapHilbert T‖^2 * (normalizedTrace (X i * X i)).re := by
    have h := (matrixMapHilbert T).le_opNorm (finiteMatrixHilbertEquiv d (X i))
    rw [matrixMapHilbert_apply,finiteMatrixHilbert_norm,finiteMatrixHilbert_norm] at h
    have hp := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
    rw [mul_pow] at hp
    have he := congrArg Complex.re (normalizedTrace_gram (X i))
    rw [(hx i).star_eq,Complex.ofReal_re] at he
    rw [he]
    exact (matrixCoordinateEnergy_le_hsNorm_sq _ _).trans hp
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) ht

end MIPStar.Connes.Moment
