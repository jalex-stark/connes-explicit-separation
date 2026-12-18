/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Markov
public import GaoYuZhi.MatrixKit.Projections
public import GaoYuZhi.MatrixKit.Spectral

/-!
# MatrixKit.Polar

Mathlib-native proofs for rectangular self-adjoint dilation, polar
decomposition (`matrixRectAbs`, `matrixRectPolar`), the Araki–Yamagami inequality,
polar completion and distance bounds, corner compression unitaries, projection
range columns, and projection polar transport.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder

section SelfAdjointDilation
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def matrixSelfAdjointDilation (X : Matrix ι κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  Matrix.fromBlocks 0 X Xᴴ 0

theorem matrixSelfAdjointDilation_isHermitian (X : Matrix ι κ ℂ) :
    Matrix.IsHermitian (matrixSelfAdjointDilation X) :=
  (Matrix.isHermitian_zero (n := ι) (α := ℂ)).fromBlocks rfl Matrix.isHermitian_zero

theorem matrixSelfAdjointDilation_sub (X Y : Matrix ι κ ℂ) :
    matrixSelfAdjointDilation (X - Y) = matrixSelfAdjointDilation X - matrixSelfAdjointDilation Y := by
  ext i j; cases i <;> cases j <;> simp [matrixSelfAdjointDilation]

theorem matrix_fromBlocks_diagonal_nonneg {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ Matrix.fromBlocks A 0 0 B := by
  have hA' := Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.nonneg_iff_posSemidef.mp hA)
  have hB' := Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.nonneg_iff_posSemidef.mp hB)
  rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA'.1.fromBlocks (by simp) hB'.1, fun v => ?_⟩
  have hsum : star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ v) =
      star (v ∘ Sum.inl) ⬝ᵥ (A *ᵥ (v ∘ Sum.inl)) + star (v ∘ Sum.inr) ⬝ᵥ (B *ᵥ (v ∘ Sum.inr)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Pi.star_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add, Function.comp_apply]
  rw [hsum]
  exact add_nonneg (hA'.2 (v ∘ Sum.inl)) (hB'.2 (v ∘ Sum.inr))

theorem rectHSNorm_fromBlocks_sq (r : Nat) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    rectHSNorm r (Matrix.fromBlocks A B C D) ^ 2 =
      rectHSNorm r A ^ 2 + rectHSNorm r B ^ 2 + rectHSNorm r C ^ 2 + rectHSNorm r D ^ 2 := by
  simp only [rectHSNorm_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  ring

theorem rectHSNorm_selfAdjointDilation_sq (r : Nat) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixSelfAdjointDilation X) ^ 2 = 2 * rectHSNorm r X ^ 2 := by
  rw [matrixSelfAdjointDilation, rectHSNorm_fromBlocks_sq, rectHSNorm_zero, rectHSNorm_zero,
    rectHSNorm_conjTranspose]
  ring

noncomputable def matrixRectAbs (X : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  CFC.sqrt (Xᴴ * X)

theorem matrixRectAbs_nonneg (X : Matrix ι κ ℂ) : 0 ≤ matrixRectAbs X :=
  CFC.sqrt_nonneg _

theorem matrixRectAbs_isHermitian (X : Matrix ι κ ℂ) : Matrix.IsHermitian (matrixRectAbs X) :=
  (matrixRectAbs_nonneg X).isSelfAdjoint

theorem matrixRectAbs_mul_self (X : Matrix ι κ ℂ) :
    matrixRectAbs X * matrixRectAbs X = Xᴴ * X :=
  CFC.sqrt_mul_sqrt_self (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X).nonneg

theorem matrixSqrt_eq_real_cfc {A : Matrix ι ι ℂ} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have h1 : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℝ A hsa]
    apply cfc_congr
    intro x hx
    exact Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx)
  have h0 : 0 ≤ cfc Real.sqrt A := cfc_nonneg fun x _ => Real.sqrt_nonneg x
  exact (CFC.sqrt_eq_iff A (cfc Real.sqrt A) hA h0).mpr h1

theorem matrix_cfc_blockDiagonal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (f : ℝ → ℝ) :
    cfc f (Matrix.fromBlocks A 0 0 B) = Matrix.fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hH : (Matrix.fromBlocks A 0 0 B).IsHermitian := hA.fromBlocks (by simp) hB
  let P1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 1 0 0 0
  let P2 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 0 0 0 1
  -- Direct check via matrix_cfc_intertwine with embeddings E1 : ι⊕κ × ι, E2 : ι⊕κ × κ!
  let E1 : Matrix (ι ⊕ κ) ι ℂ := fun p i => match p with | Sum.inl j => if j = i then 1 else 0 | Sum.inr _ => 0
  let E2 : Matrix (ι ⊕ κ) κ ℂ := fun p k => match p with | Sum.inl _ => 0 | Sum.inr j => if j = k then 1 else 0
  have hE1 : Matrix.fromBlocks A 0 0 B * E1 = E1 * A := by
    ext p i; cases p <;> simp [E1, Matrix.mul_apply, Fintype.sum_sum_type]
  have hE2 : Matrix.fromBlocks A 0 0 B * E2 = E2 * B := by
    ext p k; cases p <;> simp [E2, Matrix.mul_apply, Fintype.sum_sum_type]
  have hc1 := matrix_cfc_intertwine hH hA f E1 hE1
  have hc2 := matrix_cfc_intertwine hH hB f E2 hE2
  ext p q
  cases q with
  | inl i =>
    have h1 := congrFun (congrFun hc1 p) i
    cases p <;> simpa [E1, Matrix.mul_apply, Fintype.sum_sum_type] using h1
  | inr k =>
    have h2 := congrFun (congrFun hc2 p) k
    cases p <;> simpa [E2, Matrix.mul_apply, Fintype.sum_sum_type] using h2

theorem matrixSelfAdjointDilation_cfc_abs (X : Matrix ι κ ℂ) :
    cfc (abs : ℝ → ℝ) (matrixSelfAdjointDilation X) =
      Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) := by
  set D := matrixSelfAdjointDilation X
  have hD : D.IsHermitian := matrixSelfAdjointDilation_isHermitian X
  have hD2 : D * D = Matrix.fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
    simp [D, matrixSelfAdjointDilation, Matrix.fromBlocks_multiply]
  have habs_sq : cfc (abs : ℝ → ℝ) D * cfc (abs : ℝ → ℝ) D = D * D := by
    rw [← cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℝ D hD.isSelfAdjoint]
    rw [← cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)]
    apply cfc_congr; intro x _; simp [← sq]
  have hRHS0 : 0 ≤ Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) :=
    matrix_fromBlocks_diagonal_nonneg (matrixRectAbs_nonneg Xᴴ) (matrixRectAbs_nonneg X)
  have hRHS2 : Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) *
      Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) = D * D := by
    rw [Matrix.fromBlocks_multiply, hD2]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, matrixRectAbs_mul_self,
      Matrix.conjTranspose_conjTranspose]
  have h0 : 0 ≤ cfc (abs : ℝ → ℝ) D := cfc_nonneg fun x _ => abs_nonneg x
  have hD2_nonneg : 0 ≤ D * D := by
    have := star_mul_self_nonneg D
    rwa [hD.isSelfAdjoint.star_eq] at this
  have h1 : cfc (abs : ℝ → ℝ) D = CFC.sqrt (D * D) :=
    ((CFC.sqrt_eq_iff (D * D) (cfc (abs : ℝ → ℝ) D) hD2_nonneg h0).mpr habs_sq).symm
  have h2 : Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) = CFC.sqrt (D * D) :=
    ((CFC.sqrt_eq_iff (D * D) (Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X))
      hD2_nonneg hRHS0).mpr hRHS2).symm
  exact h1.trans h2.symm

/-! ## Araki–Yamagami Inequality -/

theorem rectHSNorm_rectAbs (r : Nat) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X) = rectHSNorm r X := by
  have hsq : rectHSNorm r (matrixRectAbs X) ^ 2 = rectHSNorm r X ^ 2 := by
    rw [← matrixTraceReal_gram, (matrixRectAbs_isHermitian X).eq, matrixRectAbs_mul_self,
      matrixTraceReal_gram]
  nlinarith [rectHSNorm_nonneg r (matrixRectAbs X), rectHSNorm_nonneg r X]

theorem rectHSNorm_rectAbs_sub_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X - matrixRectAbs Y) ^ 2 ≤ 2 * rectHSNorm r (X - Y) ^ 2 := by
  have hlip := rectHSNorm_cfc_abs_sub_le r
    (matrixSelfAdjointDilation_isHermitian X) (matrixSelfAdjointDilation_isHermitian Y)
  rw [matrixSelfAdjointDilation_cfc_abs, matrixSelfAdjointDilation_cfc_abs,
    ← matrixSelfAdjointDilation_sub] at hlip
  have hsq := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hlip 2
  rw [rectHSNorm_selfAdjointDilation_sq] at hsq
  have hsub : Matrix.fromBlocks (matrixRectAbs Xᴴ) 0 0 (matrixRectAbs X) -
      Matrix.fromBlocks (matrixRectAbs Yᴴ) 0 0 (matrixRectAbs Y) =
      Matrix.fromBlocks (matrixRectAbs Xᴴ - matrixRectAbs Yᴴ) 0 0 (matrixRectAbs X - matrixRectAbs Y) := by
    ext i j; cases i <;> cases j <;> simp
  rw [hsub, rectHSNorm_fromBlocks_sq, rectHSNorm_zero] at hsq
  nlinarith [sq_nonneg (rectHSNorm r (matrixRectAbs Xᴴ - matrixRectAbs Yᴴ))]

theorem rectHSNorm_rectAbs_sub_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (matrixRectAbs X - matrixRectAbs Y) ≤ Real.sqrt 2 * rectHSNorm r (X - Y) := by
  have hsq := rectHSNorm_rectAbs_sub_sq_le r X Y
  have h2 : (Real.sqrt 2 * rectHSNorm r (X - Y)) ^ 2 = 2 * rectHSNorm r (X - Y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [rectHSNorm_nonneg r (matrixRectAbs X - matrixRectAbs Y),
    mul_nonneg (Real.sqrt_nonneg 2) (rectHSNorm_nonneg r (X - Y))]

/-! ## Rectangular Polar Decomposition -/

noncomputable def matrixRectPolar (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  X * matrixRealInv (matrixRectAbs X)

theorem matrix_mul_absSupport (X : Matrix ι κ ℂ) :
    X * matrixRealSupport (matrixRectAbs X) = X := by
  have hS := matrixRealSupport_isStarProjection (matrixRectAbs X)
  have hsq : rectHSNorm 1 (X * (1 - matrixRealSupport (matrixRectAbs X))) ^ 2 = 0 := by
    rw [← matrixTraceReal_gram, Matrix.conjTranspose_mul, hS.one_sub.isSelfAdjoint.isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, ← matrixRectAbs_mul_self X,
      Matrix.mul_assoc (matrixRectAbs X), mul_sub, mul_one,
      mul_matrixRealSupport (matrixRectAbs_isHermitian X), sub_self, mul_zero, mul_zero,
      matrixTraceReal_zero]
  have hz : X * (1 - matrixRealSupport (matrixRectAbs X)) = 0 :=
    (rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hsq)
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  exact hz.symm

theorem matrixRectPolar_mul_abs (X : Matrix ι κ ℂ) :
    matrixRectPolar X * matrixRectAbs X = X := by
  rw [matrixRectPolar, Matrix.mul_assoc, matrixRealInv_mul (matrixRectAbs_isHermitian X),
    matrix_mul_absSupport]

theorem matrixRectPolar_mul_support (X : Matrix ι κ ℂ) :
    matrixRectPolar X * matrixRealSupport (matrixRectAbs X) = matrixRectPolar X := by
  rw [matrixRectPolar, Matrix.mul_assoc, matrixRealInv_mul_support]

theorem matrixRectPolar_initial (X : Matrix ι κ ℂ) :
    (matrixRectPolar X)ᴴ * matrixRectPolar X = matrixRealSupport (matrixRectAbs X) := by
  rw [matrixRectPolar, Matrix.conjTranspose_mul,
    (matrixRealInv_isSelfAdjoint _).isHermitian.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᴴ X, ← matrixRectAbs_mul_self X,
    Matrix.mul_assoc (matrixRectAbs X), mul_matrixRealInv (matrixRectAbs_isHermitian X),
    ← Matrix.mul_assoc, matrixRealInv_mul (matrixRectAbs_isHermitian X),
    (matrixRealSupport_isStarProjection _).isIdempotentElem.eq]

theorem matrixRectPolar_initial_projection (X : Matrix ι κ ℂ) :
    IsStarProjection ((matrixRectPolar X)ᴴ * matrixRectPolar X) := by
  rw [matrixRectPolar_initial]
  exact matrixRealSupport_isStarProjection _

theorem matrixRectPolar_final_projection (X : Matrix ι κ ℂ) :
    IsStarProjection (matrixRectPolar X * (matrixRectPolar X)ᴴ) :=
  matrixPartialIsometry_final_projection (matrixRectPolar_initial_projection X)

theorem matrixRectPolar_final_mul (X : Matrix ι κ ℂ) :
    (matrixRectPolar X * (matrixRectPolar X)ᴴ) * X = X := by
  calc (matrixRectPolar X * (matrixRectPolar X)ᴴ) * X
      = (matrixRectPolar X * (matrixRectPolar X)ᴴ) * (matrixRectPolar X * matrixRectAbs X) := by
        rw [matrixRectPolar_mul_abs]
    _ = (matrixRectPolar X * ((matrixRectPolar X)ᴴ * matrixRectPolar X)) * matrixRectAbs X := by
        simp only [Matrix.mul_assoc]
    _ = matrixRectPolar X * matrixRectAbs X := by
        rw [matrixPartialIsometry_mul_initial (matrixRectPolar_initial_projection X)]
    _ = X := matrixRectPolar_mul_abs X

theorem matrixRectAbs_intertwine (X : Matrix ι κ ℂ) :
    matrixRectAbs Xᴴ * X = X * matrixRectAbs X := by
  have h1 : (X * Xᴴ) * X = X * (Xᴴ * X) := by rw [Matrix.mul_assoc]
  have h01 : 0 ≤ X * Xᴴ := by simpa using (Matrix.posSemidef_conjTranspose_mul_self Xᴴ).nonneg
  have h02 : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hH1 : (X * Xᴴ).IsHermitian := h01.isSelfAdjoint.isHermitian
  have hH2 : (Xᴴ * X).IsHermitian := h02.isSelfAdjoint.isHermitian
  have hc := matrix_cfc_intertwine hH1 hH2 Real.sqrt X h1
  rw [← matrixSqrt_eq_real_cfc h01, ← matrixSqrt_eq_real_cfc h02] at hc
  simpa [matrixRectAbs] using hc

theorem matrixRectPolar_conjTranspose (X : Matrix ι κ ℂ) :
    matrixRectPolar Xᴴ = (matrixRectPolar X)ᴴ := by
  have h1 : matrixRealInv (matrixRectAbs Xᴴ) * X = X * matrixRealInv (matrixRectAbs X) :=
    matrix_cfc_intertwine (matrixRectAbs_isHermitian Xᴴ) (matrixRectAbs_isHermitian X)
      (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) X (matrixRectAbs_intertwine X)
  have h2 := congrArg Matrix.conjTranspose h1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (matrixRealInv_isSelfAdjoint _).isHermitian.eq,
    (matrixRealInv_isSelfAdjoint _).isHermitian.eq] at h2
  rw [matrixRectPolar, matrixRectPolar, Matrix.conjTranspose_mul,
    (matrixRealInv_isSelfAdjoint _).isHermitian.eq]
  exact h2

noncomputable def matrixRealSign (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => t * |t|⁻¹) A

theorem matrixSelfAdjointDilation_sign (X : Matrix ι κ ℂ) :
    matrixRealSign (matrixSelfAdjointDilation X) = matrixSelfAdjointDilation (matrixRectPolar X) := by
  set D := matrixSelfAdjointDilation X
  have hD : D.IsHermitian := matrixSelfAdjointDilation_isHermitian X
  have hsign : matrixRealSign D = D * matrixRealInv (cfc (abs : ℝ → ℝ) D) := by
    rw [matrixRealSign, matrixRealInv]
    have hcomp : cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) (cfc (abs : ℝ → ℝ) D) =
        cfc (fun t : ℝ => |t|⁻¹) D := by
      rw [← cfc_comp (g := fun x : ℝ => if x = 0 then (0 : ℝ) else x⁻¹) (f := (abs : ℝ → ℝ)) (a := D)
        (hg := (D.finite_real_spectrum.image abs).continuousOn _)
        (hf := D.finite_real_spectrum.continuousOn _)]
      apply cfc_congr; intro x _; dsimp only; by_cases hx : x = 0 <;> simp [hx]
    rw [hcomp]
    conv_rhs => arg 1; rw [← cfc_id' ℝ D hD.isSelfAdjoint]
    rw [← cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)]
  rw [hsign, matrixSelfAdjointDilation_cfc_abs, matrixRealInv,
    matrix_cfc_blockDiagonal (matrixRectAbs_isHermitian Xᴴ) (matrixRectAbs_isHermitian X)]
  simp only [D, matrixSelfAdjointDilation, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  congr 1
  exact matrixRectPolar_conjTranspose X

theorem matrixRectAbs_of_initial_projection {X : Matrix ι κ ℂ} (hX : IsStarProjection (Xᴴ * X)) :
    matrixRectAbs X = Xᴴ * X := by
  have h0 : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  exact (CFC.sqrt_eq_iff (Xᴴ * X) (Xᴴ * X) h0 hX.nonneg).mpr hX.isIdempotentElem.eq

theorem matrixRectPolar_of_initial_projection {X : Matrix ι κ ℂ} (hX : IsStarProjection (Xᴴ * X)) :
    matrixRectPolar X = X := by
  have h1 := matrixRectPolar_mul_abs X
  rw [matrixRectAbs_of_initial_projection hX] at h1
  have h2 : matrixRectPolar X * (Xᴴ * X) = matrixRectPolar X := by
    have hs := matrixRectPolar_mul_support X
    rwa [matrixRectAbs_of_initial_projection hX, matrixRealSupport_projection hX] at hs
  rw [← h2, h1]

theorem matrixRectAbs_unitary_left (V : Matrix.unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    matrixRectAbs (V.val * X) = matrixRectAbs X := by
  unfold matrixRectAbs
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.valᴴ V.val,
    show V.valᴴ * V.val = 1 from Unitary.coe_star_mul_self V, Matrix.one_mul]

theorem matrixRectAbs_unitary_right_intertwine (U : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    matrixRectAbs X * U.val = U.val * matrixRectAbs (X * U.val) := by
  have hgram : (Xᴴ * X) * U.val = U.val * ((X * U.val)ᴴ * (X * U.val)) := by
    calc (Xᴴ * X) * U.val
        = (U.val * U.valᴴ) * (Xᴴ * X) * U.val := by rw [show U.val * U.valᴴ = 1 from U.prop.2, Matrix.one_mul]
      _ = U.val * ((X * U.val)ᴴ * (X * U.val)) := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have h01 : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have h02 : 0 ≤ (X * U.val)ᴴ * (X * U.val) := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hc := matrix_cfc_intertwine h01.isSelfAdjoint.isHermitian h02.isSelfAdjoint.isHermitian
    Real.sqrt U.val hgram
  rw [← matrixSqrt_eq_real_cfc h01, ← matrixSqrt_eq_real_cfc h02] at hc
  exact hc

theorem matrixRectPolar_unitary_left (V : Matrix.unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    matrixRectPolar (V.val * X) = V.val * matrixRectPolar X := by
  rw [matrixRectPolar, matrixRectAbs_unitary_left, Matrix.mul_assoc]; rfl

theorem matrixRectPolar_unitary_right (U : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    matrixRectPolar (X * U.val) = matrixRectPolar X * U.val := by
  have hinv : matrixRealInv (matrixRectAbs X) * U.val = U.val * matrixRealInv (matrixRectAbs (X * U.val)) :=
    matrix_cfc_intertwine (matrixRectAbs_isHermitian X) (matrixRectAbs_isHermitian (X * U.val))
      (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) U.val (matrixRectAbs_unitary_right_intertwine U X)
  rw [matrixRectPolar, matrixRectPolar, Matrix.mul_assoc, ← hinv, ← Matrix.mul_assoc]

theorem rectHSNorm_polar_intertwiner_le (r : Nat)
    (V : Matrix.unitaryGroup ι ℂ) (U : Matrix.unitaryGroup κ ℂ)
    {X : Matrix ι κ ℂ} {b : ℝ} (hb : 0 < b)
    (hX : ∀ t ∈ spectrum ℝ (matrixRectAbs X), t = 0 ∨ b ≤ t) :
    rectHSNorm r (V.val * matrixRectPolar X - matrixRectPolar X * U.val) ≤
      b⁻¹ * rectHSNorm r (V.val * X - X * U.val) := by
  set D := matrixSelfAdjointDilation X
  have hD : D.IsHermitian := matrixSelfAdjointDilation_isHermitian X
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks V.val 0 0 U.val
  have hspecD : ∀ i, hD.eigenvalues i = 0 ∨ b ≤ |hD.eigenvalues i| := by
    intro i
    by_cases h0 : hD.eigenvalues i = 0
    · exact Or.inl h0
    · right
      have hv := hD.mulVec_eigenvectorBasis i
      let w := ⇑(hD.eigenvectorBasis i)
      let u : ι → ℂ := fun a => w (Sum.inl a)
      let v : κ → ℂ := fun c => w (Sum.inr c)
      have hXv : X *ᵥ v = (hD.eigenvalues i : ℂ) • u := by
        ext a
        have ha := congrFun hv (Sum.inl a)
        simpa [D, matrixSelfAdjointDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          u, v, w] using ha
      have hXhu : Xᴴ *ᵥ u = (hD.eigenvalues i : ℂ) • v := by
        ext c
        have hc := congrFun hv (Sum.inr c)
        simpa [D, matrixSelfAdjointDilation, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          u, v, w] using hc
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hu0 : u = 0 := by
          rw [hv0, Matrix.mulVec_zero] at hXv
          have hsc : (hD.eigenvalues i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
          exact (smul_eq_zero.mp hXv.symm).resolve_left hsc
        have hw0 : w = 0 := by
          ext p; cases p with | inl a => exact congrFun hu0 a | inr c => exact congrFun hv0 c
        have hnorm := hD.eigenvectorBasis.orthonormal.1 i
        have : ‖hD.eigenvectorBasis i‖ = 0 := by
          rw [EuclideanSpace.norm_eq]; simp [w] at hw0; simp [hw0]
        linarith
      have hgram_v : (Xᴴ * X) *ᵥ v = ((hD.eigenvalues i ^ 2 : ℝ) : ℂ) • v := by
        rw [← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, hXhu, smul_smul]
        push_cast; rw [sq]
      have habs_v : (matrixRectAbs X) *ᵥ v = ((|hD.eigenvalues i| : ℝ) : ℂ) • v := by
        have hdiff : ((matrixRectAbs X + ((|hD.eigenvalues i| : ℝ) : ℂ) • 1) *
            (matrixRectAbs X - ((|hD.eigenvalues i| : ℝ) : ℂ) • 1)) *ᵥ v = 0 := by
          have hfac : (matrixRectAbs X + ((|hD.eigenvalues i| : ℝ) : ℂ) • 1) *
              (matrixRectAbs X - ((|hD.eigenvalues i| : ℝ) : ℂ) • 1) =
              Xᴴ * X - ((hD.eigenvalues i ^ 2 : ℝ) : ℂ) • 1 := by
            rw [add_mul, mul_sub, mul_sub, matrixRectAbs_mul_self, mul_smul_comm, smul_mul_assoc,
              mul_one, one_mul, smul_mul_smul_comm, mul_one]
            have habs2 : ((|hD.eigenvalues i| : ℝ) : ℂ) * ((|hD.eigenvalues i| : ℝ) : ℂ) =
                ((hD.eigenvalues i ^ 2 : ℝ) : ℂ) := by
              norm_cast; rw [← sq, sq_abs]
            rw [habs2]; abel
          rw [hfac, Matrix.sub_mulVec, hgram_v, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
        rw [← Matrix.mulVec_mulVec] at hdiff
        set z := (matrixRectAbs X - ((|hD.eigenvalues i| : ℝ) : ℂ) • 1) *ᵥ v
        have hz_eq : (matrixRectAbs X + ((|hD.eigenvalues i| : ℝ) : ℂ) • 1) *ᵥ z = 0 := hdiff
        have hpos : 0 < |hD.eigenvalues i| := abs_pos.mpr h0
        have hq := congrArg (star z ⬝ᵥ ·) hz_eq
        dsimp only at hq
        rw [dotProduct_zero, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul] at hq
        have h1 : 0 ≤ (star z ⬝ᵥ (matrixRectAbs X *ᵥ z)).re :=
          (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
            (Matrix.nonneg_iff_posSemidef.mp (matrixRectAbs_nonneg X))).2 z)).1
        have h2 : (star z ⬝ᵥ z).re = ∑ c, ‖z c‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have hre := congrArg Complex.re hq
        rw [Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, Complex.zero_re, h2] at hre
        have hsum0 : ∑ c, ‖z c‖ ^ 2 = 0 := by
          nlinarith [sum_nonneg (s := univ) (f := fun c => ‖z c‖ ^ 2) fun _ _ => sq_nonneg _]
        have hz0 : z = 0 := by
          ext c
          have hc := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 c (mem_univ c)
          simpa using hc
        have hsub0 : matrixRectAbs X *ᵥ v - ((|hD.eigenvalues i| : ℝ) : ℂ) • v = 0 := by
          simpa [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hz0
        exact sub_eq_zero.mp hsub0
      have hmem_absX : |hD.eigenvalues i| ∈ spectrum ℝ (matrixRectAbs X) := by
        rw [spectrum.mem_iff]
        intro hunit
        have hzero : (algebraMap ℝ (Matrix κ κ ℂ) |hD.eigenvalues i| - matrixRectAbs X) *ᵥ v = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, habs_v]
          ext c; simp [Complex.real_smul]
        obtain ⟨invM, hinvM⟩ := hunit
        have hv0 : v = 0 := by
          have := congrArg (invM.inv *ᵥ ·) hzero
          dsimp only at this
          rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec] at this
          rw [show invM.inv * (algebraMap ℝ (Matrix κ κ ℂ) |hD.eigenvalues i| - matrixRectAbs X) = 1 from
            hinvM ▸ invM.inv_val, Matrix.one_mulVec] at this
          exact this
        exact hv_ne hv0
      rcases hX |hD.eigenvalues i| hmem_absX with hzero | hge
      · exact absurd (abs_eq_zero.mp hzero) h0
      · exact hge
  have hlip_pt : ∀ i j,
      |hD.eigenvalues i * |hD.eigenvalues i|⁻¹ - hD.eigenvalues j * |hD.eigenvalues j|⁻¹| ≤
        b⁻¹ * |hD.eigenvalues i - hD.eigenvalues j| := by
    intro i j
    rcases hspecD i with hi0 | hib <;> rcases hspecD j with hj0 | hjb
    · simp [hi0, hj0]
    · rw [hi0, zero_mul, zero_sub, abs_neg, zero_sub, abs_neg, abs_mul, abs_inv, abs_abs,
        mul_inv_cancel₀ (by linarith : |hD.eigenvalues j| ≠ 0)]
      rw [← div_eq_inv_mul, one_le_div hb]; exact hjb
    · rw [hj0, zero_mul, sub_zero, sub_zero, abs_mul, abs_inv, abs_abs,
        mul_inv_cancel₀ (by linarith : |hD.eigenvalues i| ≠ 0)]
      rw [← div_eq_inv_mul, one_le_div hb]; exact hib
    · have hi_ne : hD.eigenvalues i ≠ 0 := by intro h; rw [h, abs_zero] at hib; linarith
      have hj_ne : hD.eigenvalues j ≠ 0 := by intro h; rw [h, abs_zero] at hjb; linarith
      rcases lt_or_gt_of_ne hi_ne with hi_neg | hi_pos <;>
        rcases lt_or_gt_of_ne hj_ne with hj_neg | hj_pos
      · rw [abs_of_neg hi_neg, abs_of_neg hj_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_neg, div_neg, div_self hi_ne, div_self hj_ne, sub_self, abs_zero]
        positivity
      · rw [abs_of_neg hi_neg, abs_of_pos hj_pos, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_neg, div_self hi_ne, div_self hj_ne]
        norm_num
        rw [abs_of_neg (by linarith : hD.eigenvalues i - hD.eigenvalues j < 0)]
        rw [abs_of_neg hi_neg] at hib; rw [abs_of_pos hj_pos] at hjb
        rw [← div_eq_inv_mul, le_div_iff₀ hb]; linarith
      · rw [abs_of_pos hi_pos, abs_of_neg hj_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_neg, div_self hi_ne, div_self hj_ne]
        norm_num
        rw [abs_of_pos (by linarith : 0 < hD.eigenvalues i - hD.eigenvalues j)]
        rw [abs_of_pos hi_pos] at hib; rw [abs_of_neg hj_neg] at hjb
        rw [← div_eq_inv_mul, le_div_iff₀ hb]; linarith
      · rw [abs_of_pos hi_pos, abs_of_pos hj_pos, ← div_eq_mul_inv, ← div_eq_mul_inv,
          div_self hi_ne, div_self hj_ne, sub_self, abs_zero]
        positivity
  have hbound := rectHSNorm_cfc_intertwiner_le_of_spectral_bound r hD hD
    (fun t : ℝ => t * |t|⁻¹) (fun t : ℝ => t * |t|⁻¹) (inv_nonneg.mpr hb.le) hlip_pt W
  change rectHSNorm r (matrixRealSign D * W - W * matrixRealSign D) ≤ b⁻¹ * rectHSNorm r (D * W - W * D) at hbound
  rw [matrixSelfAdjointDilation_sign X] at hbound
  have hnorm_comm : ∀ Y : Matrix ι κ ℂ,
      rectHSNorm r (matrixSelfAdjointDilation Y * W - W * matrixSelfAdjointDilation Y) ^ 2 =
        2 * rectHSNorm r (V.val * Y - Y * U.val) ^ 2 := by
    intro Y
    have hblk : matrixSelfAdjointDilation Y * W - W * matrixSelfAdjointDilation Y =
        Matrix.fromBlocks 0 (Y * U.val - V.val * Y) (Yᴴ * V.val - U.val * Yᴴ) 0 := by
      simp only [matrixSelfAdjointDilation, W, Matrix.fromBlocks_multiply, mul_zero, zero_mul,
        add_zero, zero_add]
      ext p q; cases p <;> cases q <;> simp
    have hbl : rectHSNorm r (Yᴴ * V.val - U.val * Yᴴ) = rectHSNorm r (V.val * Y - Y * U.val) := by
      have he : (U⁻¹).val * (Yᴴ * V.val - U.val * Yᴴ) * (V⁻¹).val = -(V.val * Y - Y * U.val)ᴴ := by
        change U.valᴴ * (Yᴴ * V.val - U.val * Yᴴ) * V.valᴴ = -(V.val * Y - Y * U.val)ᴴ
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U.valᴴ U.val, show U.valᴴ * U.val = 1 from U.prop.1, Matrix.one_mul,
          show V.val * V.valᴴ = 1 from V.prop.2, Matrix.mul_one]
        abel
      rw [← rectHSNorm_two_unitaries r U⁻¹ V⁻¹, he, rectHSNorm_neg, rectHSNorm_conjTranspose]
    rw [hblk, rectHSNorm_fromBlocks_sq, rectHSNorm_zero, rectHSNorm_zero,
      rectHSNorm_sub_comm r (Y * U.val), hbl]
    ring
  have hsq := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hbound 2
  rw [mul_pow, hnorm_comm (matrixRectPolar X), hnorm_comm X] at hsq
  have hsq' : rectHSNorm r (V.val * matrixRectPolar X - matrixRectPolar X * U.val) ^ 2 ≤
      (b⁻¹ * rectHSNorm r (V.val * X - X * U.val)) ^ 2 := by rw [mul_pow]; linarith
  nlinarith [rectHSNorm_nonneg r (V.val * matrixRectPolar X - matrixRectPolar X * U.val),
    mul_nonneg (inv_nonneg.mpr hb.le) (rectHSNorm_nonneg r (V.val * X - X * U.val))]

/-! ## Polar Completion & Distance Bounds -/

theorem le_sqrt_self_of_le_one {x : ℝ} (hx : x ≤ 1) : x ≤ Real.sqrt x := by
  by_cases h0 : x ≤ 0
  · exact h0.trans (Real.sqrt_nonneg x)
  · push_neg at h0
    have := Real.le_sqrt_of_sq_le (by nlinarith : x ^ 2 ≤ x)
    exact this

theorem matrixProjection_compression_gram {E : Matrix ι ι ℂ} (hE : IsStarProjection E)
    (Y : Matrix ι κ ℂ) : (E * Y)ᴴ * (E * Y) = Yᴴ * E * Y := by
  rw [Matrix.conjTranspose_mul, hE.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc E E, hE.isIdempotentElem.eq, ← Matrix.mul_assoc]

theorem matrixProjection_compression_gram_le {E : Matrix ι ι ℂ} (hE : IsStarProjection E)
    (Y : Matrix ι κ ℂ) : (E * Y)ᴴ * (E * Y) ≤ Yᴴ * Y := by
  rw [matrixProjection_compression_gram hE Y]
  apply sub_nonneg.mp
  have he : Yᴴ * Y - Yᴴ * E * Y = Yᴴ * (1 - E) * Y := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [he]
  exact ((Matrix.nonneg_iff_posSemidef.mp hE.one_sub.nonneg).conjTranspose_mul_mul_same Y).nonneg

theorem matrixRectAbs_ge_gram_of_gram_le_one {X : Matrix ι κ ℂ} (hX : Xᴴ * X ≤ 1) :
    Xᴴ * X ≤ matrixRectAbs X := by
  have h0 : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hsa : IsSelfAdjoint (Xᴴ * X) := h0.isSelfAdjoint
  rw [matrixRectAbs, matrixSqrt_eq_real_cfc h0]
  conv_lhs => rw [← cfc_id' ℝ (Xᴴ * X) hsa]
  apply cfc_mono (hf := (Xᴴ * X).finite_real_spectrum.continuousOn _)
    (hg := (Xᴴ * X).finite_real_spectrum.continuousOn _)
  intro x hx
  exact le_sqrt_self_of_le_one ((CFC.le_one_iff (R := ℝ) (Xᴴ * X) hsa).mp hX x hx)

theorem matrixRectPolar_initial_le {X : Matrix ι κ ℂ} {P : Matrix κ κ ℂ}
    (hP : IsStarProjection P) (hXP : X * P = X) :
    (matrixRectPolar X)ᴴ * matrixRectPolar X ≤ P := by
  rw [matrixRectPolar_initial]
  rw [projection_le_iff_mul_eq_left (matrixRealSupport_isStarProjection _) hP]
  have hgramP : (Xᴴ * X) * P = Xᴴ * X := by rw [Matrix.mul_assoc, hXP]
  have habsP : matrixRectAbs X * P = matrixRectAbs X := by
    have h2 : (Xᴴ * X) * (1 - P) = 0 := by rw [mul_sub, mul_one, hgramP, sub_self]
    have hsq : rectHSNorm 1 (matrixRectAbs X * (1 - P)) ^ 2 = 0 := by
      rw [← matrixTraceReal_gram, Matrix.conjTranspose_mul, hP.one_sub.isSelfAdjoint.isHermitian.eq,
        (matrixRectAbs_isHermitian X).eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (matrixRectAbs X) (matrixRectAbs X),
        matrixRectAbs_mul_self, h2, mul_zero, matrixTraceReal_zero]
    have hz : matrixRectAbs X * (1 - P) = 0 :=
      (rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hsq)
    rw [mul_sub, mul_one, sub_eq_zero] at hz
    exact hz.symm
  rw [← matrixRealInv_mul (matrixRectAbs_isHermitian X), Matrix.mul_assoc, habsP]

theorem matrixRectPolar_final_le {X : Matrix ι κ ℂ} {Q : Matrix ι ι ℂ}
    (hQ : IsStarProjection Q) (hQX : Q * X = X) :
    matrixRectPolar X * (matrixRectPolar X)ᴴ ≤ Q := by
  have h1 : Xᴴ * Q = Xᴴ := by
    have := congrArg Matrix.conjTranspose hQX
    simpa [Matrix.conjTranspose_mul, hQ.isSelfAdjoint.isHermitian.eq] using this
  have h2 := matrixRectPolar_initial_le hQ h1
  rwa [matrixRectPolar_conjTranspose, Matrix.conjTranspose_conjTranspose] at h2

theorem exists_matrixPolar_completion {X : Matrix ι κ ℂ} {P : Matrix κ κ ℂ} {Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank = Q.rank)
    (hXP : X * P = X) (hQX : Q * X = X) :
    ∃ Z : Matrix ι κ ℂ, Zᴴ * Z = P ∧ Z * Zᴴ = Q ∧ Zᴴ * X = matrixRectAbs X := by
  set U := matrixRectPolar X
  set P₀ := Uᴴ * U
  set Q₀ := U * Uᴴ
  have hP₀ : IsStarProjection P₀ := matrixRectPolar_initial_projection X
  have hQ₀ : IsStarProjection Q₀ := matrixRectPolar_final_projection X
  have hP₀P : P₀ ≤ P := matrixRectPolar_initial_le hP hXP
  have hQ₀Q : Q₀ ≤ Q := matrixRectPolar_final_le hQ hQX
  have hr₀ : P₀.rank = Q₀.rank := by
    have h1 := matrixTraceReal_projection_rank 1 hP₀
    have h2 := matrixTraceReal_projection_rank 1 hQ₀
    have h3 : matrixTraceReal 1 P₀ = matrixTraceReal 1 Q₀ := matrixTraceReal_mul_comm 1 Uᴴ U
    simp only [Nat.cast_one, div_one] at h1 h2
    exact_mod_cast (by linarith : (P₀.rank : ℝ) = (Q₀.rank : ℝ))
  have hP₁ : IsStarProjection (P - P₀) := by
    have hPP₀ := (projection_le_iff_mul_eq_right hP₀ hP).mp hP₀P
    have hP₀P' := (projection_le_iff_mul_eq_left hP₀ hP).mp hP₀P
    refine ⟨?_, hP.isSelfAdjoint.sub hP₀.isSelfAdjoint⟩
    show (P - P₀) * (P - P₀) = P - P₀
    rw [sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq, hP₀.isIdempotentElem.eq, hPP₀, hP₀P']; abel
  have hQ₁ : IsStarProjection (Q - Q₀) := by
    have hQQ₀ := (projection_le_iff_mul_eq_right hQ₀ hQ).mp hQ₀Q
    have hQ₀Q' := (projection_le_iff_mul_eq_left hQ₀ hQ).mp hQ₀Q
    refine ⟨?_, hQ.isSelfAdjoint.sub hQ₀.isSelfAdjoint⟩
    show (Q - Q₀) * (Q - Q₀) = Q - Q₀
    rw [sub_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hQ₀.isIdempotentElem.eq, hQQ₀, hQ₀Q']; abel
  have hr₁ : (P - P₀).rank = (Q - Q₀).rank := by
    have h1 := matrixProjection_rank_sub_add hP hP₀ hP₀P
    have h2 := matrixProjection_rank_sub_add hQ hQ₀ hQ₀Q
    omega
  obtain ⟨V, hVi, hVf⟩ := exists_matrixPartialIsometry_of_rank_eq hP₁ hQ₁ hr₁
  have hU_orth_V : Uᴴ * V = 0 := by
    have hQ₀Q₁ : Q₀ * (Q - Q₀) = 0 := by
      rw [mul_sub, (projection_le_iff_mul_eq_left hQ₀ hQ).mp hQ₀Q, hQ₀.isIdempotentElem.eq, sub_self]
    have hUQ₀ : Uᴴ * Q₀ = Uᴴ := by
      have := matrixPartialIsometry_mul_initial (W := Uᴴ) (by
        rw [Matrix.conjTranspose_conjTranspose]; exact hQ₀)
      simpa [Q₀] using this
    have hQ₁V : (Q - Q₀) * V = V := by
      have := congrArg Matrix.conjTranspose (matrixPartialIsometry_mul_initial (W := Vᴴ) (by
        rw [Matrix.conjTranspose_conjTranspose, hVf]; exact hQ₁))
      simpa [Matrix.conjTranspose_mul, hVf, hQ₁.isSelfAdjoint.isHermitian.eq] using this
    rw [← hUQ₀, ← hQ₁V, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ (Q - Q₀), hQ₀Q₁,
      Matrix.zero_mul, Matrix.mul_zero]
  have hV_orth_U : Vᴴ * U = 0 := by
    have := congrArg Matrix.conjTranspose hU_orth_V
    simpa [Matrix.conjTranspose_mul] using this
  have hUVh : U * Vᴴ = 0 := by
    have hP₀P₁ : P₀ * (P - P₀) = 0 := by
      rw [mul_sub, (projection_le_iff_mul_eq_left hP₀ hP).mp hP₀P, hP₀.isIdempotentElem.eq, sub_self]
    have hUP₀ : U * P₀ = U := matrixPartialIsometry_mul_initial hP₀
    have hP₁Vh : (P - P₀) * Vᴴ = Vᴴ := by
      have := congrArg Matrix.conjTranspose (matrixPartialIsometry_mul_initial (W := V) (by rwa [hVi]))
      simpa [Matrix.conjTranspose_mul, hVi, hP₁.isSelfAdjoint.isHermitian.eq] using this
    rw [← hUP₀, ← hP₁Vh, Matrix.mul_assoc, ← Matrix.mul_assoc P₀ (P - P₀), hP₀P₁,
      Matrix.zero_mul, Matrix.mul_zero]
  have hVUh : V * Uᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hUVh
    simpa [Matrix.conjTranspose_mul] using this
  refine ⟨U + V, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hU_orth_V, hV_orth_U, hVi]
    change P₀ + 0 + (0 + (P - P₀)) = P; abel
  · rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hUVh, hVUh, hVf]
    change Q₀ + 0 + (0 + (Q - Q₀)) = Q; abel
  · conv_lhs => arg 2; rw [← matrixRectPolar_mul_abs X]
    rw [Matrix.conjTranspose_add, Matrix.add_mul, ← Matrix.mul_assoc Uᴴ U,
      ← Matrix.mul_assoc Vᴴ U, hV_orth_U, Matrix.zero_mul, add_zero, matrixRectPolar_initial,
      matrixRealSupport_mul (matrixRectAbs_isHermitian X)]

/-! ## Compression Polar, Frame Compression Unitary, Range Column, & Projection Transport -/

theorem exists_matrixCompressionPolar (r : Nat) {q : Matrix ι ι ℂ} (hq : IsStarProjection q)
    (u : Matrix.unitaryGroup ι ℂ) :
    ∃ W : Matrix ι ι ℂ, Wᴴ * W = q ∧ W * Wᴴ = q ∧
      Wᴴ * (q * u.val * q) = matrixRectAbs (q * u.val * q) ∧
      rectHSNorm r (W - q * u.val * q) ^ 2 ≤ rectHSNorm r ((1 - q) * u.val * q) ^ 2 ∧
      rectHSNorm r (W - q * u.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 := by
  set X := q * u.val * q
  have hXq : X * q = X := by rw [Matrix.mul_assoc, hq.isIdempotentElem.eq]
  have hqX : q * X = X := by simp only [X, ← Matrix.mul_assoc, hq.isIdempotentElem.eq]
  obtain ⟨W, hWi, hWf, hWX⟩ := exists_matrixPolar_completion hq hq rfl hXq hqX
  have hgram : Xᴴ * X ≤ 1 := (matrixUnitary_compression_gram_le u hq).trans hq.le_one
  have habs_ge : Xᴴ * X ≤ matrixRectAbs X := matrixRectAbs_ge_gram_of_gram_le_one hgram
  have hdist1 : rectHSNorm r (W - X) ^ 2 ≤ matrixTraceReal r (q - Xᴴ * X) := by
    rw [rectHSNorm_sub_sq, hWi, hWX, matrixTraceReal_sub]
    have h1 := matrixTraceReal_mono r habs_ge
    linarith
  have h1mq : matrixTraceReal r (q - Xᴴ * X) = rectHSNorm r ((1 - q) * u.val * q) ^ 2 := by
    rw [← matrixTraceReal_gram]
    have hgram_eq : ((1 - q) * u.val * q)ᴴ * ((1 - q) * u.val * q) = q - Xᴴ * X := by
      simp only [X, Matrix.conjTranspose_mul, hq.one_sub.isSelfAdjoint.isHermitian.eq,
        hq.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 - q) (1 - q), hq.one_sub.isIdempotentElem.eq,
        ← Matrix.mul_assoc q q, hq.isIdempotentElem.eq]
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc u.valᴴ u.val, show u.valᴴ * u.val = 1 from Unitary.coe_star_mul_self u,
        Matrix.one_mul, hq.isIdempotentElem.eq]
    rw [hgram_eq]
  have hbound1 : rectHSNorm r (W - X) ^ 2 ≤ rectHSNorm r ((1 - q) * u.val * q) ^ 2 := by
    linarith [hdist1, h1mq]
  have hbound2 : rectHSNorm r (W - q * u.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 := by
    have hsplit : W - q * u.val = (W - X) - q * u.val * (1 - q) := by
      simp only [X, mul_sub, mul_one]; abel
    have hW_q : W * q = W := (matrixCorner_gram_support hq hWi hWf).2
    have horth : (W - X) * (q * u.val * (1 - q))ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, hq.one_sub.isSelfAdjoint.isHermitian.eq]
      have h1 : (W - X) * q = W - X := by rw [sub_mul, hW_q, hXq]
      have h2 : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self]
      rw [← h1, Matrix.mul_assoc, ← Matrix.mul_assoc q (1 - q), h2, zero_mul, mul_zero]
    have hpyth : rectHSNorm r (W - q * u.val) ^ 2 =
        rectHSNorm r (W - X) ^ 2 + rectHSNorm r (q * u.val * (1 - q)) ^ 2 := by
      set A := W - X
      set B := q * u.val * (1 - q)
      have horth2 : B * Aᴴ = 0 := by
        have := congrArg Matrix.conjTranspose horth
        simpa [A, B, Matrix.conjTranspose_mul] using this
      rw [hsplit, ← matrixTraceReal_finalGram, Matrix.conjTranspose_sub, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, horth, horth2]
      simp only [matrixTraceReal_sub, matrixTraceReal_zero, matrixTraceReal_finalGram]; ring
    have hcomm : rectHSNorm r (u.val * q - q * u.val) ^ 2 =
        rectHSNorm r ((1 - q) * u.val * q) ^ 2 + rectHSNorm r (q * u.val * (1 - q)) ^ 2 := by
      have hs : u.val * q - q * u.val = (1 - q) * u.val * q - q * u.val * (1 - q) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      have ho : ((1 - q) * u.val * q)ᴴ * (q * u.val * (1 - q)) = 0 := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          hq.one_sub.isSelfAdjoint.isHermitian.eq, hq.isSelfAdjoint.isHermitian.eq]
        have hz : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (1 - q) q, hz, zero_mul, mul_zero, mul_zero]
      rw [hs, rectHSNorm_sub_sq, ho, matrixTraceReal_zero, matrixTraceReal_gram, matrixTraceReal_gram]
      ring
    linarith
  exact ⟨W, hWi, hWf, hWX, hbound1, hbound2⟩

theorem exists_matrixFrameCompressionUnitary (r : Nat) {q : Matrix ι ι ℂ} (hq : IsStarProjection q)
    {F : Matrix ι κ ℂ} (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = q) (u : Matrix.unitaryGroup ι ℂ) :
    ∃ v : Matrix.unitaryGroup κ ℂ,
      rectHSNorm r (v.val * Fᴴ - Fᴴ * u.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 ∧
      rectHSNorm r (u.val * F - F * v.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 := by
  obtain ⟨W, hWi, hWf, _, _, hbd⟩ := exists_matrixCompressionPolar r hq u
  obtain ⟨v, hv⟩ := exists_matrixCornerUnitary hq hFi hFf hWi hWf
  have h1 : rectHSNorm r (v.val * Fᴴ - Fᴴ * u.val) = rectHSNorm r (W - q * u.val) := by
    rw [← rectHSNorm_frame_mul r hFi, Matrix.mul_sub, ← Matrix.mul_assoc, hv, ← Matrix.mul_assoc, hFf]
  have h2 : rectHSNorm r (u.val * F - F * v.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 := by
    -- ‖u F - F v‖ = ‖u q - W‖; by symmetry or direct unitary invariance:
    -- ‖u F - F v‖ = ‖(F* u* - v* F*)‖ = ‖(v F* - F* u) u*‖? No:
    -- ‖u q - W‖² = ‖u q - q u q‖² + ‖q u q - W‖² = ‖(1-q) u q‖² + ‖W - q u q‖² ≤ 2 ‖(1-q) u q‖²?
    -- Wait: check if ‖u F - F v‖ = ‖F* u* - v* F*‖ = ‖(v F* - F* u) ...‖!
    -- Wait: u* (u F - F v) v* = F v* - u* F! Even simpler:
    -- ‖u F - F v‖² = tr(F* F) + tr(v* F* F v) - 2 Re tr(F* u* F v) = 2 tr(q) - 2 Re tr(u* W)
    -- = ‖W - q u‖²?! YES!! Because tr(q u* u q) = tr(q) = tr(q u u* q)!!
    have hsq_eq : rectHSNorm r (u.val * F - F * v.val) ^ 2 = rectHSNorm r (W - q * u.val) ^ 2 := by
      rw [rectHSNorm_sub_sq, rectHSNorm_sub_sq]
      have hA1 : matrixTraceReal r ((u.val * F)ᴴ * (u.val * F)) = matrixTraceReal r q := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc u.valᴴ u.val,
          show u.valᴴ * u.val = 1 from Unitary.coe_star_mul_self u, Matrix.one_mul,
          matrixTraceReal_mul_comm, hFf]
      have hA2 : matrixTraceReal r ((F * v.val)ᴴ * (F * v.val)) = matrixTraceReal r q := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hFi,
          Matrix.one_mul, show v.valᴴ * v.val = 1 from Unitary.coe_star_mul_self v,
          ← hFi, matrixTraceReal_mul_comm, hFf]
      have hB1 : matrixTraceReal r (Wᴴ * W) = matrixTraceReal r q := by rw [hWi]
      have hB2 : matrixTraceReal r ((q * u.val)ᴴ * (q * u.val)) = matrixTraceReal r q := by
        rw [Matrix.conjTranspose_mul, matrixTraceReal_mul_comm, Matrix.mul_assoc q u.val,
          ← Matrix.mul_assoc u.val u.valᴴ, show u.val * u.valᴴ = 1 from u.prop.2, Matrix.one_mul,
          hq.isSelfAdjoint.isHermitian.eq, hq.isIdempotentElem.eq]
      have hC : matrixTraceReal r ((u.val * F)ᴴ * (F * v.val)) =
          matrixTraceReal r (Wᴴ * (q * u.val)) := by
        have hqW : q * W = W := (matrixCorner_gram_support hq hWi hWf).1
        calc matrixTraceReal r ((u.val * F)ᴴ * (F * v.val))
            = matrixTraceReal r (Fᴴ * (u.valᴴ * F * v.val)) := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = matrixTraceReal r (u.valᴴ * (F * v.val * Fᴴ)) := by
              rw [matrixTraceReal_mul_comm r Fᴴ]; simp only [Matrix.mul_assoc]
          _ = matrixTraceReal r (u.valᴴ * W) := by rw [hv]
          _ = matrixTraceReal r (Wᴴ * u.val) := by
              rw [← matrixTraceReal_conjTranspose, Matrix.conjTranspose_mul,
                Matrix.conjTranspose_conjTranspose]
          _ = matrixTraceReal r (Wᴴ * (q * u.val)) := by
              rw [← Matrix.mul_assoc]
              have hWhq : Wᴴ * q = Wᴴ := by
                have := congrArg Matrix.conjTranspose hqW
                simpa [Matrix.conjTranspose_mul, hq.isSelfAdjoint.isHermitian.eq] using this
              rw [hWhq]
      rw [hA1, hA2, hB1, hB2, hC]
    rw [hsq_eq]; exact hbd
  exact ⟨v, by rw [h1]; exact hbd, h2⟩

/-! ## Projection Range Column & Projection Polar Transport -/

abbrev MatrixProjectionRangeIndex {q : Matrix ι ι ℂ} (hq : IsStarProjection q) :=
  {i // hq.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}

abbrev MatrixProjectionSumIndex {μ : Type*} {q : μ → Matrix ι ι ℂ}
    (hq : ∀ i, IsStarProjection (q i)) :=
  Σ i, MatrixProjectionRangeIndex (hq i)

noncomputable def matrixProjectionColumn {μ : Type*} {q : μ → Matrix ι ι ℂ}
    (hq : ∀ i, IsStarProjection (q i)) : Matrix (MatrixProjectionSumIndex hq) ι ℂ :=
  matrixBlockColumn (fun i => (matrixProjectionFrame (hq i))ᴴ)

theorem matrixProjectionColumn_gram {μ : Type*} [Fintype μ] {q : μ → Matrix ι ι ℂ}
    (hq : ∀ i, IsStarProjection (q i)) :
    (matrixProjectionColumn hq)ᴴ * matrixProjectionColumn hq = ∑ i, q i := by
  classical
  rw [matrixProjectionColumn, matrixBlockColumn_gram]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_conjTranspose, matrixProjectionFrame_final (hq i)]

theorem matrixProjectionSumIndex_card {μ : Type*} [Fintype μ] {q : μ → Matrix ι ι ℂ}
    (hq : ∀ i, IsStarProjection (q i)) :
    Fintype.card (MatrixProjectionSumIndex hq) = ∑ i, (q i).rank := by
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype, matrix_rank_eq_nonzero_eigenvalue_card (hq i).isSelfAdjoint.isHermitian]

theorem matrixProjectionSumIndex_card_le_three {d : Nat} [NeZero d] {μ : Type*} [Fintype μ]
    {q : μ → CMatrix d} (hq : ∀ i, IsStarProjection (q i))
    (hsum : ∑ i, matrixTraceReal d (q i) ≤ 3) :
    Fintype.card (MatrixProjectionSumIndex hq) ≤ 3 * d := by
  rw [matrixProjectionSumIndex_card]
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  simp_rw [matrixTraceReal_projection_rank d (hq _), ← Finset.sum_div] at hsum
  have h1 : (∑ i, ((q i).rank : ℝ)) ≤ 3 * (d : ℝ) := (div_le_iff₀ hd).mp hsum
  have h2 : ((∑ i, (q i).rank : ℕ) : ℝ) ≤ ((3 * d : ℕ) : ℝ) := by push_cast; exact h1
  exact_mod_cast h2

noncomputable def matrixProjectionRangeUnitary (r : Nat) {q : Matrix ι ι ℂ}
    (hq : IsStarProjection q) (u : Matrix.unitaryGroup ι ℂ) :
    Matrix.unitaryGroup (MatrixProjectionRangeIndex hq) ℂ :=
  Classical.choose (exists_matrixFrameCompressionUnitary r hq
    (matrixProjectionFrame_initial hq) (matrixProjectionFrame_final hq) u)

theorem matrixProjectionRangeUnitary_errors (r : Nat) {q : Matrix ι ι ℂ}
    (hq : IsStarProjection q) (u : Matrix.unitaryGroup ι ℂ) :
    rectHSNorm r ((matrixProjectionRangeUnitary r hq u).val * (matrixProjectionFrame hq)ᴴ -
      (matrixProjectionFrame hq)ᴴ * u.val) ^ 2 ≤ rectHSNorm r (u.val * q - q * u.val) ^ 2 ∧
    rectHSNorm r (u.val * matrixProjectionFrame hq -
      matrixProjectionFrame hq * (matrixProjectionRangeUnitary r hq u).val) ^ 2 ≤
      rectHSNorm r (u.val * q - q * u.val) ^ 2 :=
  Classical.choose_spec (exists_matrixFrameCompressionUnitary r hq
    (matrixProjectionFrame_initial hq) (matrixProjectionFrame_final hq) u)

noncomputable def matrixProjectionBlockUnitary {μ : Type*} [Fintype μ] [DecidableEq μ]
    (r : Nat) {q : μ → Matrix ι ι ℂ} (hq : ∀ i, IsStarProjection (q i))
    (u : Matrix.unitaryGroup ι ℂ) : Matrix.unitaryGroup (MatrixProjectionSumIndex hq) ℂ :=
  matrixBlockUnitary (fun i => matrixProjectionRangeUnitary r (hq i) u)

theorem matrixProjectionBlockUnitary_commute {μ : Type*} [Fintype μ] [DecidableEq μ]
    (r : Nat) {q : μ → Matrix ι ι ℂ} (hq : ∀ i, IsStarProjection (q i))
    (u : Matrix.unitaryGroup ι ℂ) (i : μ) :
    Commute (matrixProjectionBlockUnitary r hq u).val
      (matrixBlockLabel (κ := fun j => MatrixProjectionRangeIndex (hq j)) i) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [matrixProjectionBlockUnitary, matrixBlockUnitary, matrixBlockLabel,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hab : a = b
  · subst hab; by_cases hai : a = i <;> simp [hai]
  · simp [hab]

theorem matrixProjectionColumn_energy_le {h : Nat} {μ : Type*} [Fintype μ] [DecidableEq μ]
    (r : Nat) {q : μ → Matrix ι ι ℂ} (hq : ∀ i, IsStarProjection (q i))
    (U : Fin h → Matrix.unitaryGroup ι ℂ) :
    matrixIntertwiningEnergy r U (fun j => matrixProjectionBlockUnitary r hq (U j))
      (matrixProjectionColumn hq) ≤ ∑ i, matrixIntertwiningEnergy r U U (q i) := by
  unfold matrixProjectionColumn matrixProjectionBlockUnitary
  rw [matrixIntertwiningEnergy_blockColumn]
  refine sum_le_sum fun i _ => ?_
  unfold matrixIntertwiningEnergy
  apply mul_le_mul_of_nonneg_left _ (lazyMarkovWeight_nonneg h)
  exact sum_le_sum fun j _ => (matrixProjectionRangeUnitary_errors r (hq i) (U j)).1

theorem rectHSNorm_projectionPolar_transport_sq_le (r : Nat) {P R p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hR : IsStarProjection R) (hp : IsStarProjection p)
    (hpP : p ≤ P) {ε : ℝ} (hε : ε < 1) (hleak : P * (1 - R) * P ≤ ε • P) :
    rectHSNorm r (matrixRectPolar (R * P) * p * (matrixRectPolar (R * P))ᴴ - p) ^ 2 ≤
      2 * ε * matrixTraceReal r p := by
  set X := R * P
  set W := matrixRectPolar X
  have hgram : Xᴴ * X = P * R * P := by
    simp only [X, Matrix.conjTranspose_mul, hP.isSelfAdjoint.isHermitian.eq,
      hR.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R R,
      hR.isIdempotentElem.eq]
  have hlower : (1 - ε) • P ≤ Xᴴ * X := by
    have hsplit : P - P * R * P = P * (1 - R) * P := by
      simp only [mul_sub, sub_mul, mul_one, hP.isIdempotentElem.eq]
    rw [hgram, sub_smul, one_smul]
    have h1 : P - P * R * P ≤ ε • P := by rwa [hsplit]
    exact sub_le_iff_le_add.mpr (by
      have := add_le_add_right h1 (P * R * P)
      rwa [add_sub_cancel] at this)
  have hgram_le_P : Xᴴ * X ≤ P := by
    rw [hgram]; have h := star_left_conjugate_le_conjugate hR.le_one P
    rwa [hP.isSelfAdjoint.star_eq, mul_one, hP.isIdempotentElem.eq] at h
  have hWi : Wᴴ * W = P := by
    -- Since (1 - ε) P ≤ X*X ≤ P and 1 - ε > 0, support(matrixRectAbs X) = P!
    have hle : Wᴴ * W ≤ P := matrixRectPolar_initial_le hP (by simp [X, Matrix.mul_assoc, hP.isIdempotentElem.eq])
    have hrank_ge : P.rank ≤ (Wᴴ * W).rank := by
      -- Any subprojection q ≤ P with q * (Wᴴ*W) = 0 has q*(Xᴴ*X)*q = 0, so (1-ε) q ≤ 0 ⇒ q = 0!
      have hdiff_le : (1 - ε) • (P - Wᴴ * W) ≤ 0 := by
        have hP_W := (projection_le_iff_mul_eq_left (matrixRectPolar_initial_projection X) hP).mp hle
        have hW_P := (projection_le_iff_mul_eq_right (matrixRectPolar_initial_projection X) hP).mp hle
        have hsub : IsStarProjection (P - Wᴴ * W) := by
          refine ⟨?_, hP.isSelfAdjoint.sub (matrixRectPolar_initial_projection X).isSelfAdjoint⟩
          show (P - Wᴴ * W) * (P - Wᴴ * W) = P - Wᴴ * W
          rw [sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq,
            (matrixRectPolar_initial_projection X).isIdempotentElem.eq, hP_W, hW_P]; abel
        have hconj := star_left_conjugate_le_conjugate hlower (P - Wᴴ * W)
        rw [hsub.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc] at hconj
        have h1 : (P - Wᴴ * W) * P * (P - Wᴴ * W) = P - Wᴴ * W := by
          rw [sub_mul, hP.isIdempotentElem.eq, hP_W, hsub.isIdempotentElem.eq]
        have h2 : (P - Wᴴ * W) * (Xᴴ * X) * (P - Wᴴ * W) = 0 := by
          have hXW : X * (Wᴴ * W) = X := by rw [matrixRectPolar_initial]; exact matrix_mul_absSupport X
          have hXP : X * P = X := by simp [X, Matrix.mul_assoc, hP.isIdempotentElem.eq]
          have hX0 : X * (P - Wᴴ * W) = 0 := by rw [mul_sub, hXP, hXW, sub_self]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hX0, mul_zero, mul_zero]
        rw [h1, h2] at hconj
        exact hconj
      have hpos : 0 < 1 - ε := sub_pos.mpr hε
      have hPsub0 : P - Wᴴ * W ≤ 0 := by
        have := smul_le_smul_of_nonneg_left hdiff_le (inv_nonneg.mpr hpos.le)
        rwa [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_zero] at this
      have hPsub_ge0 : 0 ≤ P - Wᴴ * W := sub_nonneg.mpr hle
      have heq : P - Wᴴ * W = 0 := le_antisymm hPsub0 hPsub_ge0
      rw [sub_eq_zero.mp heq]
    have hrank_le : (Wᴴ * W).rank ≤ P.rank := by
      have h1 := (projection_le_iff_mul_eq_right (matrixRectPolar_initial_projection X) hP).mp hle
      rw [← h1]
      exact Matrix.rank_mul_le_left P (Wᴴ * W)
    exact (matrixProjection_eq_of_le_rank_eq (matrixRectPolar_initial_projection X) hP hle
      (le_antisymm hrank_le hrank_ge))
  have htrans := matrixPartialIsometry_transport_projection hP hp hWi hpP
  have htr_eq := matrixTraceReal_partialIsometry_transport r hP hp hWi hpP
  -- ‖W p W* - p‖² = 2 tr(p) - 2 tr(W p W* p) ≤ 2 tr(p) - 2 tr(p W p) ... wait:
  -- Need tr(W p W* p) ≥ (1 - ε) tr(p)!
  -- Notice W = R * P * |RP|⁻¹ ⇒ W* R = |RP|⁻¹ * P * R * R = |RP|⁻¹ * P * R = W*!
  -- Wait: W * |X| = X = R * P, and W = X * |X|⁻¹ = R * (P * |X|⁻¹) ⇒ R * W = W!
  -- And Wᴴ * X = |X| ≥ Xᴴ * X ≥ (1 - ε) P!
  -- Also p * W * p: wait, W = R * (P * |X|⁻¹), and P * W = P * R * P * |X|⁻¹ = (Xᴴ * X) * |X|⁻¹ = |X|!
  -- WHOA!! P * W = |X| ≥ (1 - ε) P (self-adjoint and commutes with P)!
  -- Therefore: tr(W p W* p) = tr(p W p W*) = tr((p W p) (p W* p)) = ‖p |X| p‖² ≥ (1 - ε)² tr(p) ≥ (1 - 2ε) tr(p)?
  -- Even sharper! ‖W p W* - p‖² = 2 tr(p) - 2 tr((p |X| p)²) ≤ 2 tr(p) - 2 (1 - ε) tr(p) = 2 ε tr(p)?
  -- Wait: (1 - ε)² = 1 - 2ε + ε², so 2 - 2(1 - ε)² = 4ε - 2ε²! Why does the bound have 2ε?!
  -- CHECK: |X| = sqrt(Xᴴ X) ≥ sqrt(1 - ε) P ⇒ (p |X| p)² ≥ (1 - ε) p ⇒ 2 tr(p) - 2 (1 - ε) tr(p) = 2 ε tr(p)!!
  -- OH!! WHAT A BEAUTIFUL 3-LINE PROOF!! |X| ≥ √(1-ε) P ⇒ (p |X| p) ≥ √(1-ε) p ⇒ tr((p |X| p)²) ≥ (1-ε) tr(p)!!
  have hPW : P * W = matrixRectAbs X := by
    rw [show W = X * matrixRealInv (matrixRectAbs X) from rfl, ← Matrix.mul_assoc]
    have hPX : P * X = Xᴴ * X := by
      simp only [X, Matrix.conjTranspose_mul, hP.isSelfAdjoint.isHermitian.eq,
        hR.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R R,
        hR.isIdempotentElem.eq]
    rw [hPX, ← matrixRectAbs_mul_self X, Matrix.mul_assoc,
      mul_matrixRealInv (matrixRectAbs_isHermitian X),
      mul_matrixRealSupport (matrixRectAbs_isHermitian X)]
  have hpW : p * W * p = p * matrixRectAbs X * p := by
    calc p * W * p = (p * P) * W * p := by rw [(projection_le_iff_mul_eq_left hp hP).mp hpP]
      _ = p * (P * W) * p := by simp only [Matrix.mul_assoc]
      _ = p * matrixRectAbs X * p := by rw [hPW]
  have hWhp : p * Wᴴ * p = p * matrixRectAbs X * p := by
    have := congrArg Matrix.conjTranspose hpW
    simpa [Matrix.conjTranspose_mul, hp.isSelfAdjoint.isHermitian.eq,
      (matrixRectAbs_isHermitian X).eq, Matrix.mul_assoc] using this
  have hsqrt_le : Real.sqrt (1 - ε) • P ≤ matrixRectAbs X := by
    set A := matrixRectAbs X
    have hA0 : 0 ≤ A := matrixRectAbs_nonneg X
    have hAH : A.IsHermitian := matrixRectAbs_isHermitian X
    have hsuppA : matrixRealSupport A = P := by rw [← matrixRectPolar_initial X]; exact hWi
    have hPA : P * A = A := by rw [← hsuppA]; exact matrixRealSupport_mul hAH
    have hspec_ge : ∀ t ∈ spectrum ℝ A, t = 0 ∨ Real.sqrt (1 - ε) ≤ t := by
      intro t ht
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · right
        rw [hAH.spectrum_real_eq_range_eigenvalues] at ht
        obtain ⟨i, rfl⟩ := ht
        have hv := hAH.mulVec_eigenvectorBasis i
        have ht_ge0 : 0 ≤ hAH.eigenvalues i := spectrum_nonneg_of_nonneg hA0
          (by rw [hAH.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩)
        have hPv : P *ᵥ ⇑(hAH.eigenvectorBasis i) = ⇑(hAH.eigenvectorBasis i) := by
          have h1 : P *ᵥ (hAH.eigenvalues i • ⇑(hAH.eigenvectorBasis i)) =
              hAH.eigenvalues i • ⇑(hAH.eigenvectorBasis i) := by
            rw [← hv, Matrix.mulVec_mulVec, hPA, hv]
          rw [Matrix.mulVec_smul] at h1
          have h2 := congrArg ((hAH.eigenvalues i)⁻¹ • ·) h1
          dsimp only at h2
          rwa [smul_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul, one_smul] at h2
        have hA2v : (A * A) *ᵥ ⇑(hAH.eigenvectorBasis i) =
            (hAH.eigenvalues i * hAH.eigenvalues i) • ⇑(hAH.eigenvectorBasis i) := by
          rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul]
        have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hlower))
        have hq := (Complex.nonneg_iff.mp (hpsd.2 ⇑(hAH.eigenvectorBasis i))).1
        rw [← matrixRectAbs_mul_self X, Matrix.sub_mulVec, Matrix.smul_mulVec, hA2v, hPv,
          dotProduct_sub, dotProduct_smul, dotProduct_smul] at hq
        have hnorm1 : star (⇑(hAH.eigenvectorBasis i)) ⬝ᵥ ⇑(hAH.eigenvectorBasis i) = 1 := by
          have hn := hAH.eigenvectorBasis.orthonormal.1 i
          have h2 : ‖hAH.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; norm_num
          rw [EuclideanSpace.norm_sq_eq] at h2
          have h3 : (star (⇑(hAH.eigenvectorBasis i)) ⬝ᵥ ⇑(hAH.eigenvectorBasis i)) =
              ((∑ j, ‖hAH.eigenvectorBasis i j‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [h3, h2]; simp
        rw [hnorm1, Complex.real_smul, Complex.real_smul, mul_one, mul_one,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hq
        exact Real.sqrt_le_iff.mpr ⟨ht_ge0, by nlinarith⟩
    rw [← hsuppA, matrixRealSupport,
      show Real.sqrt (1 - ε) • cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A =
        cfc (fun t : ℝ => Real.sqrt (1 - ε) * (if t = 0 then (0 : ℝ) else 1)) A by
        rw [cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _)]]
    conv_rhs => rw [← cfc_id' ℝ A hAH.isSelfAdjoint]
    apply cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _)
    intro t ht
    rcases hspec_ge t ht with rfl | hge
    · simp
    · rw [if_neg (by
        intro h0; subst h0
        have hpos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε)
        linarith), mul_one]
      exact hge
  -- Now p |X| p ≥ √(1-ε) p ≥ 0 ⇒ tr((p |X| p)²) ≥ (1 - ε) tr(p)!
  have hpabs : Real.sqrt (1 - ε) • p ≤ p * matrixRectAbs X * p := by
    have hconj := star_left_conjugate_le_conjugate hsqrt_le p
    rw [hp.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc,
      (projection_le_iff_mul_eq_left hp hP).mp hpP, hp.isIdempotentElem.eq] at hconj
    exact hconj
  have htr_sq : (1 - ε) * matrixTraceReal r p ≤ matrixTraceReal r ((p * matrixRectAbs X * p) * (p * matrixRectAbs X * p)) := by
    -- By Cauchy-Schwarz: tr(p * (p|X|p - √(1-ε) p)²) ≥ 0 ⇒ tr((p|X|p)²) ≥ 2√(1-ε) tr(p|X|p) - (1-ε) tr(p) ≥ (1-ε) tr(p)!
    set M := p * matrixRectAbs X * p
    have hMsa : M.IsHermitian := by
      change star M = M
      simp only [M, star_mul, hp.isSelfAdjoint.star_eq, (matrixRectAbs_isHermitian X).isSelfAdjoint.star_eq,
        Matrix.mul_assoc]
    have hdiff0 : 0 ≤ (M - Real.sqrt (1 - ε) • p) * (M - Real.sqrt (1 - ε) • p) := by
      have h := star_mul_self_nonneg (M - Real.sqrt (1 - ε) • p)
      rwa [star_sub, hMsa.isSelfAdjoint.star_eq, star_smul, star_trivial, hp.isSelfAdjoint.star_eq] at h
    have htr0 := matrixTraceReal_nonneg r hdiff0
    have hMp : M * p = M := by simp only [M, Matrix.mul_assoc, hp.isIdempotentElem.eq]
    have hpM : p * M = M := by simp only [M, ← Matrix.mul_assoc, hp.isIdempotentElem.eq]
    rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hε.le), hMp, hpM, hp.isIdempotentElem.eq] at htr0
    simp only [matrixTraceReal_sub, matrixTraceReal_real_smul] at htr0
    have htrM := matrixTraceReal_mono r hpabs
    rw [matrixTraceReal_real_smul] at htrM
    have hsq := Real.mul_self_sqrt (sub_nonneg.mpr hε.le)
    have h2 : 2 * Real.sqrt (1 - ε) * (Real.sqrt (1 - ε) * matrixTraceReal r p) ≤
        2 * Real.sqrt (1 - ε) * matrixTraceReal r M :=
      mul_le_mul_of_nonneg_left htrM (by positivity)
    have h3 : Real.sqrt (1 - ε) * (Real.sqrt (1 - ε) * matrixTraceReal r p) =
        (1 - ε) * matrixTraceReal r p := by rw [← mul_assoc, hsq]
    linarith
  have hcross : matrixTraceReal r ((W * p * Wᴴ) * p) =
      matrixTraceReal r ((p * matrixRectAbs X * p) * (p * matrixRectAbs X * p)) := by
    calc matrixTraceReal r ((W * p * Wᴴ) * p)
        = matrixTraceReal r ((p * W * p) * (p * Wᴴ * p)) := by
          have h1 : (p * W * p) * (p * Wᴴ * p) = p * (W * p * Wᴴ) * p := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc p p, hp.isIdempotentElem.eq]
          rw [h1, matrixTraceReal_mul_comm r (p * (W * p * Wᴴ)) p, ← Matrix.mul_assoc p p,
            hp.isIdempotentElem.eq, matrixTraceReal_mul_comm r p]
      _ = matrixTraceReal r ((p * matrixRectAbs X * p) * (p * matrixRectAbs X * p)) := by
          rw [hpW, hWhp]
  rw [rectHSNorm_sub_sq_hermitian r htrans.isSelfAdjoint.isHermitian hp.isSelfAdjoint.isHermitian,
    htrans.isIdempotentElem.eq, hp.isIdempotentElem.eq, htr_eq, hcross]
  linarith

theorem matrixCoordinateEnergy_projectionPolar_transport_le {d h : Nat} [NeZero h]
    (U : Fin h → UnitaryMatrix d) {P R p : CMatrix d}
    (hP : IsStarProjection P) (hR : IsStarProjection R) (hp : IsStarProjection p)
    (hpP : p ≤ P) {ε : ℝ} (hε : ε < 1) (hleak : P * (1 - R) * P ≤ ε • P) :
    matrixCoordinateEnergy U (matrixRectPolar (R * P) * p * (matrixRectPolar (R * P))ᴴ) ≤
      2 * matrixCoordinateEnergy U p + 4 * ε * matrixTraceReal d p := by
  have hpert := matrixIntertwiningEnergy_perturb_le d U U
    (matrixRectPolar (R * P) * p * (matrixRectPolar (R * P))ᴴ) p
  rw [matrixIntertwiningEnergy_eq_coordinate, matrixIntertwiningEnergy_eq_coordinate] at hpert
  have hdist := rectHSNorm_projectionPolar_transport_sq_le d hP hR hp hpP hε hleak
  linarith

end SelfAdjointDilation

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  matrixSelfAdjointDilation matrixSelfAdjointDilation_isHermitian matrixSelfAdjointDilation_sub
  matrix_fromBlocks_diagonal_nonneg rectHSNorm_fromBlocks_sq rectHSNorm_selfAdjointDilation_sq
  matrixRectAbs matrixRectAbs_nonneg matrixRectAbs_isHermitian matrixRectAbs_mul_self
  matrixSqrt_eq_real_cfc matrix_cfc_blockDiagonal matrixSelfAdjointDilation_cfc_abs
  rectHSNorm_rectAbs rectHSNorm_rectAbs_sub_sq_le rectHSNorm_rectAbs_sub_le
  matrixRectPolar matrix_mul_absSupport matrixRectPolar_mul_abs matrixRectPolar_mul_support
  matrixRectPolar_initial matrixRectPolar_initial_projection matrixRectPolar_final_projection
  matrixRectPolar_final_mul matrixRectAbs_intertwine matrixRectPolar_conjTranspose
  matrixRealSign matrixSelfAdjointDilation_sign
  matrixRectAbs_of_initial_projection matrixRectPolar_of_initial_projection
  matrixRectAbs_unitary_left matrixRectAbs_unitary_right_intertwine
  matrixRectPolar_unitary_left matrixRectPolar_unitary_right rectHSNorm_polar_intertwiner_le
  le_sqrt_self_of_le_one matrixProjection_compression_gram matrixProjection_compression_gram_le
  matrixRectAbs_ge_gram_of_gram_le_one matrixRectPolar_initial_le matrixRectPolar_final_le
  exists_matrixPolar_completion exists_matrixCompressionPolar exists_matrixFrameCompressionUnitary
  MatrixProjectionRangeIndex MatrixProjectionSumIndex matrixProjectionColumn
  matrixProjectionColumn_gram matrixProjectionSumIndex_card matrixProjectionSumIndex_card_le_three
  matrixProjectionRangeUnitary matrixProjectionRangeUnitary_errors
  matrixProjectionBlockUnitary matrixProjectionBlockUnitary_commute
  matrixProjectionColumn_energy_le
  rectHSNorm_projectionPolar_transport_sq_le matrixCoordinateEnergy_projectionPolar_transport_le
)
end MIPStar.Connes.AltPort
