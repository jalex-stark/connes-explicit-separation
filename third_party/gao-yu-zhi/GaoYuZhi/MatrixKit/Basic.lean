/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# MatrixKit.Basic

Mathlib-native foundation for finite-dimensional complex matrices:
normalized trace, Hilbert–Schmidt norm (square and rectangular), operator norm,
unitary metric, Hilbert-space structure on `CMatrix d`, block reindexing,
mixed operator-to-HS norm, and basic positivity/Cauchy–Schwarz inequalities.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder

abbrev CMatrix (d : Nat) := Matrix (Fin d) (Fin d) ℂ
abbrev UnitaryMatrix (d : Nat) := Matrix.unitaryGroup (Fin d) ℂ

/-! ## Normalized Trace & Square Hilbert–Schmidt Norm -/

noncomputable def normalizedTrace {d : Nat} (A : CMatrix d) : ℂ :=
  A.trace / (d : ℂ)

noncomputable def hsNorm {d : Nat} (A : CMatrix d) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / (d : ℝ))

section SquareBasic
variable {d : Nat}

theorem hsNorm_nonneg (A : CMatrix d) : 0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

@[simp] theorem hsNorm_zero : hsNorm (0 : CMatrix d) = 0 := by
  simp [hsNorm]

@[simp] theorem hsNorm_neg (A : CMatrix d) : hsNorm (-A) = hsNorm A := by
  simp [hsNorm]

theorem hsNorm_sq (A : CMatrix d) : hsNorm A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / (d : ℝ) :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg d))

theorem hsNorm_sub_comm (A B : CMatrix d) : hsNorm (A - B) = hsNorm (B - A) := by
  rw [← neg_sub B A, hsNorm_neg]

@[simp] theorem hsNorm_smul (c : ℂ) (A : CMatrix d) : hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [hsNorm, hsNorm, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

theorem hsNorm_real_smul (t : ℝ) (A : CMatrix d) : hsNorm (t • A) = |t| * hsNorm A := by
  rw [← Complex.coe_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem hsNorm_conjTranspose (A : CMatrix d) : hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm
  congr 2
  rw [Finset.sum_comm]
  simp [Matrix.conjTranspose_apply]

theorem trace_gram_re (A : CMatrix d) : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem trace_gram_eq (A : CMatrix d) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem normalizedTrace_re (A : CMatrix d) : (normalizedTrace A).re = A.trace.re / (d : ℝ) := by
  rw [normalizedTrace, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

@[simp] theorem normalizedTrace_zero : normalizedTrace (0 : CMatrix d) = 0 := by
  simp [normalizedTrace]

@[simp] theorem normalizedTrace_add (A B : CMatrix d) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  simp [normalizedTrace, add_div]

@[simp] theorem normalizedTrace_sub (A B : CMatrix d) :
    normalizedTrace (A - B) = normalizedTrace A - normalizedTrace B := by
  simp [normalizedTrace, sub_div]

@[simp] theorem normalizedTrace_smul (c : ℂ) (A : CMatrix d) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp [normalizedTrace, mul_div_assoc]

theorem normalizedTrace_real_smul (c : ℝ) (A : CMatrix d) :
    (normalizedTrace (c • A)).re = c * (normalizedTrace A).re := by
  rw [← Complex.coe_smul, normalizedTrace_smul, Complex.re_ofReal_mul]

@[simp] theorem normalizedTrace_star (A : CMatrix d) :
    normalizedTrace (star A) = star (normalizedTrace A) := by
  rw [normalizedTrace, normalizedTrace, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose,
    star_div₀]
  simp

theorem normalizedTrace_mul_comm (A B : CMatrix d) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem normalizedTrace_sum {ι : Type*} (s : Finset ι) (X : ι → CMatrix d) :
    normalizedTrace (∑ i ∈ s, X i) = ∑ i ∈ s, normalizedTrace (X i) := by
  simp [normalizedTrace, Finset.sum_div]

theorem normalizedTrace_gram (A : CMatrix d) :
    normalizedTrace (star A * A) = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
  rw [normalizedTrace, Matrix.star_eq_conjTranspose, trace_gram_eq, hsNorm_sq,
    Complex.ofReal_div, Complex.ofReal_natCast]

@[simp] theorem normalizedTrace_one [NeZero d] : normalizedTrace (1 : CMatrix d) = 1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [normalizedTrace, hd]

@[simp] theorem hsNorm_one [NeZero d] : hsNorm (1 : CMatrix d) = 1 := by
  have h1 : hsNorm (1 : CMatrix d) ^ 2 = 1 := by
    have h := congrArg Complex.re (normalizedTrace_gram (1 : CMatrix d))
    rw [star_one, one_mul, normalizedTrace_one, Complex.ofReal_re, Complex.one_re] at h
    exact h.symm
  nlinarith [hsNorm_nonneg (1 : CMatrix d)]

@[simp] theorem hsNorm_eq_zero_iff [NeZero d] (A : CMatrix d) : hsNorm A = 0 ↔ A = 0 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  constructor
  · intro h
    have hsq : (∑ i, ∑ j, ‖A i j‖ ^ 2) / (d : ℝ) = 0 := by
      rw [← hsNorm_sq, h, zero_pow two_ne_zero]
    have hsum : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right hd.ne'
    ext i j
    have hi : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum i (mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (mem_univ j)
    simpa using hj
  · rintro rfl; exact hsNorm_zero

theorem hsNorm_add_le (A B : CMatrix d) : hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  by_cases hd : d = 0
  · subst hd; simp [hsNorm]
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  rw [← sq_le_sq₀ (hsNorm_nonneg _) (add_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))]
  have hcs : ∑ i, ∑ j, ‖A i j‖ * ‖B i j‖ ≤
      Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ∑ j, ‖B i j‖ ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖))
  have h1 : ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖A i j‖ * ‖B i j‖) +
      (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
    calc ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2
        ≤ ∑ i, ∑ j, (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            change ‖A i j + B i j‖ ^ 2 ≤ _
            have ht := norm_add_le (A i j) (B i j)
            nlinarith [norm_nonneg (A i j), norm_nonneg (B i j), norm_nonneg (A i j + B i j)]
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  have hmul : hsNorm A * hsNorm B =
      Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ∑ j, ‖B i j‖ ^ 2)) / (d : ℝ) := by
    rw [hsNorm, hsNorm,
      ← Real.sqrt_mul (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hdp.le),
      div_mul_div_comm,
      Real.sqrt_div (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)),
      Real.sqrt_mul_self hdp.le]
  rw [add_sq, mul_assoc (2 : ℝ), hsNorm_sq, hsNorm_sq, hsNorm_sq, hmul]
  have hdiv1 := div_le_div_of_nonneg_right h1 hdp.le
  rw [add_div, add_div, mul_div_assoc] at hdiv1
  have hdiv2 := div_le_div_of_nonneg_right hcs hdp.le
  linarith

theorem hsNorm_add_sq_le_two (X Y : CMatrix d) :
    hsNorm (X + Y) ^ 2 ≤ 2 * hsNorm X ^ 2 + 2 * hsNorm Y ^ 2 := by
  have h := hsNorm_add_le X Y
  nlinarith [hsNorm_nonneg X, hsNorm_nonneg Y, hsNorm_nonneg (X + Y), sq_nonneg (hsNorm X - hsNorm Y)]

theorem hsNorm_unitary_mul (U : UnitaryMatrix d) (A : CMatrix d) : hsNorm (U.val * A) = hsNorm A := by
  have hsq : hsNorm (U.val * A) ^ 2 = hsNorm A ^ 2 := by
    have h1 := normalizedTrace_gram (U.val * A)
    have h2 : star (U.val * A) * (U.val * A) = star A * A := by
      rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star U.val),
        Unitary.coe_star_mul_self U, one_mul]
    rw [h2, normalizedTrace_gram] at h1
    exact_mod_cast h1.symm
  nlinarith [hsNorm_nonneg (U.val * A), hsNorm_nonneg A]

theorem hsNorm_mul_unitary (A : CMatrix d) (U : UnitaryMatrix d) : hsNorm (A * U.val) = hsNorm A := by
  rw [← hsNorm_conjTranspose, Matrix.conjTranspose_mul, ← hsNorm_conjTranspose A]
  exact hsNorm_unitary_mul (star U) Aᴴ

/-! ## Unitary Metric -/

noncomputable def unitaryDist (U V : UnitaryMatrix d) : ℝ := hsNorm (U.val - V.val)
noncomputable def unitaryLength (U : UnitaryMatrix d) : ℝ := unitaryDist U 1

theorem unitaryDist_nonneg (U V : UnitaryMatrix d) : 0 ≤ unitaryDist U V := hsNorm_nonneg _
theorem unitaryDist_comm (U V : UnitaryMatrix d) : unitaryDist U V = unitaryDist V U := hsNorm_sub_comm _ _
@[simp] theorem unitaryDist_self (U : UnitaryMatrix d) : unitaryDist U U = 0 := by simp [unitaryDist]

theorem unitaryDist_triangle (U V W : UnitaryMatrix d) :
    unitaryDist U W ≤ unitaryDist U V + unitaryDist V W := by
  simpa only [unitaryDist, sub_add_sub_cancel] using hsNorm_add_le (U.val - V.val) (V.val - W.val)

theorem unitaryDist_mul_left (U V W : UnitaryMatrix d) :
    unitaryDist (U * V) (U * W) = unitaryDist V W := by
  change hsNorm (U.val * V.val - U.val * W.val) = hsNorm (V.val - W.val)
  rw [← mul_sub]
  exact hsNorm_unitary_mul U _

theorem unitaryDist_mul_right (U V W : UnitaryMatrix d) :
    unitaryDist (U * W) (V * W) = unitaryDist U V := by
  change hsNorm (U.val * W.val - V.val * W.val) = hsNorm (U.val - V.val)
  rw [← sub_mul]
  exact hsNorm_mul_unitary _ W

theorem unitaryDist_eq_length (U V : UnitaryMatrix d) :
    unitaryDist U V = unitaryLength (U * V⁻¹) := by
  rw [unitaryLength, ← unitaryDist_mul_right (U * V⁻¹) 1 V, mul_assoc, inv_mul_cancel, mul_one, one_mul]

theorem unitaryDist_le_two [NeZero d] (U V : UnitaryMatrix d) : unitaryDist U V ≤ 2 := by
  calc hsNorm (U.val - V.val)
      = hsNorm (U.val + (-V.val)) := by rw [sub_eq_add_neg]
    _ ≤ hsNorm U.val + hsNorm (-V.val) := hsNorm_add_le _ _
    _ = hsNorm (U.val * (1 : CMatrix d)) + hsNorm (V.val * (1 : CMatrix d)) := by
        rw [hsNorm_neg, mul_one, mul_one]
    _ = 2 := by rw [hsNorm_unitary_mul, hsNorm_unitary_mul, hsNorm_one]; norm_num

theorem unitaryLength_neg_one [NeZero d] : unitaryLength (-1 : UnitaryMatrix d) = 2 := by
  have h1 : ((-1 : UnitaryMatrix d).val - (1 : UnitaryMatrix d).val) = (-2 : ℂ) • (1 : CMatrix d) := by
    change -(1 : CMatrix d) - (1 : CMatrix d) = (-2 : ℂ) • (1 : CMatrix d)
    ext i j; simp; ring
  rw [unitaryLength, unitaryDist, h1, hsNorm_smul, hsNorm_one, mul_one]
  norm_num

end SquareBasic

/-! ## Rectangular Trace & Hilbert–Schmidt Norm -/

section RectBasic
variable {ι κ ν ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ι'] [Fintype κ']

noncomputable def matrixTraceReal (r : Nat) (A : Matrix ι ι ℂ) : ℝ :=
  A.trace.re / (r : ℝ)

noncomputable def rectHSNorm (r : Nat) (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / (r : ℝ))

theorem rectHSNorm_nonneg (r : Nat) (A : Matrix ι κ ℂ) : 0 ≤ rectHSNorm r A := Real.sqrt_nonneg _

@[simp] theorem rectHSNorm_zero (r : Nat) : rectHSNorm r (0 : Matrix ι κ ℂ) = 0 := by
  simp [rectHSNorm]

theorem rectHSNorm_sq (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / (r : ℝ) :=
  Real.sq_sqrt (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg r))

@[simp] theorem rectHSNorm_neg (r : Nat) (A : Matrix ι κ ℂ) : rectHSNorm r (-A) = rectHSNorm r A := by
  simp [rectHSNorm]

theorem rectHSNorm_sub_comm (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A - B) = rectHSNorm r (B - A) := by
  rw [← neg_sub B A, rectHSNorm_neg]

@[simp] theorem rectHSNorm_smul (r : Nat) (c : ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (c • A) = ‖c‖ * rectHSNorm r A := by
  rw [rectHSNorm, rectHSNorm, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, mul_div_assoc]

@[simp] theorem rectHSNorm_conjTranspose (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r Aᴴ = rectHSNorm r A := by
  unfold rectHSNorm; congr 2; rw [Finset.sum_comm]; simp [Matrix.conjTranspose_apply]

theorem rectHSNorm_eq_hsNorm {d : Nat} (A : CMatrix d) : rectHSNorm d A = hsNorm A := rfl

theorem rectHSNorm_eq_zero_iff {r : Nat} (hr : 0 < r) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = 0 ↔ A = 0 := by
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  constructor
  · intro h
    have hsq : (∑ i, ∑ j, ‖A i j‖ ^ 2) / (r : ℝ) = 0 := by rw [← rectHSNorm_sq, h]; ring
    have hsum : ∑ i, ∑ j, ‖A i j‖ ^ 2 = 0 := (div_eq_zero_iff.mp hsq).resolve_right hrp.ne'
    ext i j
    have hi : ∑ j', ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum i (mem_univ i)
    have hj : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (mem_univ j)
    simpa using hj
  · rintro rfl; exact rectHSNorm_zero r

theorem rectHSNorm_add_le (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A + B) ≤ rectHSNorm r A + rectHSNorm r B := by
  by_cases hr : r = 0
  · subst hr; simp [rectHSNorm]
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  rw [← sq_le_sq₀ (rectHSNorm_nonneg _ _) (add_nonneg (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _))]
  have hcs : ∑ i, ∑ j, ‖A i j‖ * ‖B i j‖ ≤
      Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ∑ j, ‖B i j‖ ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × κ))
        (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖))
  have h1 : ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2 ≤
      (∑ i, ∑ j, ‖A i j‖ ^ 2) + 2 * (∑ i, ∑ j, ‖A i j‖ * ‖B i j‖) + (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
    calc ∑ i, ∑ j, ‖(A + B) i j‖ ^ 2
        ≤ ∑ i, ∑ j, (‖A i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖) + ‖B i j‖ ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            change ‖A i j + B i j‖ ^ 2 ≤ _
            have ht := norm_add_le (A i j) (B i j)
            nlinarith [norm_nonneg (A i j), norm_nonneg (B i j), norm_nonneg (A i j + B i j)]
      _ = _ := by simp [sum_add_distrib, ← mul_sum]
  have hmul : rectHSNorm r A * rectHSNorm r B =
      Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * (∑ i, ∑ j, ‖B i j‖ ^ 2)) / (r : ℝ) := by
    rw [rectHSNorm, rectHSNorm,
      ← Real.sqrt_mul (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hrp.le),
      div_mul_div_comm,
      Real.sqrt_div (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)),
      Real.sqrt_mul_self hrp.le]
  rw [add_sq, mul_assoc (2 : ℝ), rectHSNorm_sq, rectHSNorm_sq, rectHSNorm_sq, hmul]
  have hdiv1 := div_le_div_of_nonneg_right h1 hrp.le
  rw [add_div, add_div, mul_div_assoc] at hdiv1
  have hdiv2 := div_le_div_of_nonneg_right hcs hrp.le
  linarith

theorem rectHSNorm_add_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X + Y) ^ 2 ≤ 2 * rectHSNorm r X ^ 2 + 2 * rectHSNorm r Y ^ 2 := by
  have h := rectHSNorm_add_le r X Y
  nlinarith [rectHSNorm_nonneg r X, rectHSNorm_nonneg r Y, rectHSNorm_nonneg r (X + Y),
    sq_nonneg (rectHSNorm r X - rectHSNorm r Y)]

theorem rectHSNorm_sub_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ^ 2 ≤ 2 * rectHSNorm r X ^ 2 + 2 * rectHSNorm r Y ^ 2 := by
  simpa only [sub_eq_add_neg, rectHSNorm_neg] using rectHSNorm_add_sq_le r X (-Y)

theorem rect_trace_gram_re (A : Matrix ι κ ℂ) : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem rectHSNorm_eq_sqrt_gram (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = Real.sqrt ((Aᴴ * A).trace.re / (r : ℝ)) := by
  rw [rectHSNorm, rect_trace_gram_re]

@[simp] theorem matrixTraceReal_zero (r : Nat) : matrixTraceReal r (0 : Matrix ι ι ℂ) = 0 := by
  simp [matrixTraceReal]

@[simp] theorem matrixTraceReal_add (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A + B) = matrixTraceReal r A + matrixTraceReal r B := by
  simp [matrixTraceReal, add_div]

@[simp] theorem matrixTraceReal_sub (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A - B) = matrixTraceReal r A - matrixTraceReal r B := by
  simp [matrixTraceReal, sub_div]

@[simp] theorem matrixTraceReal_sum {μ : Type*} (r : Nat) (s : Finset μ) (A : μ → Matrix ι ι ℂ) :
    matrixTraceReal r (∑ i ∈ s, A i) = ∑ i ∈ s, matrixTraceReal r (A i) := by
  simp [matrixTraceReal, Complex.re_sum, Finset.sum_div]

@[simp] theorem matrixTraceReal_real_smul (r : Nat) (c : ℝ) (A : Matrix ι ι ℂ) :
    matrixTraceReal r (c • A) = c * matrixTraceReal r A := by
  simp [matrixTraceReal, mul_div_assoc]

theorem matrixTraceReal_mul_comm (r : Nat) (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    matrixTraceReal r (A * B) = matrixTraceReal r (B * A) := by
  rw [matrixTraceReal, matrixTraceReal, Matrix.trace_mul_comm]

theorem matrixTraceReal_conjTranspose (r : Nat) (A : Matrix ι ι ℂ) :
    matrixTraceReal r Aᴴ = matrixTraceReal r A := by
  simp [matrixTraceReal, Matrix.trace_conjTranspose]

theorem matrixTraceReal_gram (r : Nat) (X : Matrix ι κ ℂ) :
    matrixTraceReal r (Xᴴ * X) = rectHSNorm r X ^ 2 := by
  rw [matrixTraceReal, rect_trace_gram_re, rectHSNorm_sq]

theorem matrixTraceReal_finalGram (r : Nat) (X : Matrix ι κ ℂ) :
    matrixTraceReal r (X * Xᴴ) = rectHSNorm r X ^ 2 := by
  rw [matrixTraceReal_mul_comm, matrixTraceReal_gram]

theorem rectHSNorm_sub_sq (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ^ 2 =
      matrixTraceReal r (Xᴴ * X) + matrixTraceReal r (Yᴴ * Y) - 2 * matrixTraceReal r (Xᴴ * Y) := by
  rw [← matrixTraceReal_gram, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [matrixTraceReal_sub]
  have hsym : matrixTraceReal r (Yᴴ * X) = matrixTraceReal r (Xᴴ * Y) := by
    rw [← matrixTraceReal_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  linarith

theorem rectHSNorm_sub_sq_hermitian (r : Nat) {X Y : Matrix ι ι ℂ}
    (hX : Matrix.IsHermitian X) (hY : Matrix.IsHermitian Y) :
    rectHSNorm r (X - Y) ^ 2 =
      matrixTraceReal r (X * X) - 2 * matrixTraceReal r (X * Y) + matrixTraceReal r (Y * Y) := by
  rw [rectHSNorm_sub_sq, hX.eq, hY.eq]; ring

theorem rectHSNorm_unitary_mul [DecidableEq ι] (r : Nat)
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * A) = rectHSNorm r A := by
  have hsq : rectHSNorm r (U.val * A) ^ 2 = rectHSNorm r A ^ 2 := by
    rw [← matrixTraceReal_gram, ← matrixTraceReal_gram, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
      show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U, Matrix.one_mul]
  nlinarith [rectHSNorm_nonneg r (U.val * A), rectHSNorm_nonneg r A]

theorem rectHSNorm_mul_unitary [DecidableEq κ] (r : Nat)
    (A : Matrix ι κ ℂ) (U : Matrix.unitaryGroup κ ℂ) :
    rectHSNorm r (A * U.val) = rectHSNorm r A := by
  rw [← rectHSNorm_conjTranspose, Matrix.conjTranspose_mul, ← rectHSNorm_conjTranspose r A]
  exact rectHSNorm_unitary_mul r (star U) Aᴴ

theorem rectHSNorm_two_unitaries [DecidableEq ι] [DecidableEq κ] (r : Nat)
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * A * V.val) = rectHSNorm r A := by
  rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul]

theorem rectHSNorm_reindex (r : Nat) (e : ι ≃ ι') (f : κ ≃ κ') (A : Matrix ι κ ℂ) :
    rectHSNorm r (Matrix.reindex e f A) = rectHSNorm r A := by
  unfold rectHSNorm
  congr 2
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [e.symm.sum_comp (fun i => ∑ j, ‖A i (f.symm j)‖ ^ 2)]
  exact sum_congr rfl fun i _ => f.symm.sum_comp (fun j => ‖A i j‖ ^ 2)

theorem matrixTraceReal_nonneg [DecidableEq ι] (r : Nat) {A : Matrix ι ι ℂ} (hA : 0 ≤ A) :
    0 ≤ matrixTraceReal r A := by
  have hpsd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hA
  have htr : 0 ≤ A.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    exact sum_nonneg fun i _ => (Complex.nonneg_iff.mp (hpsd.diag_nonneg)).1
  exact div_nonneg htr (Nat.cast_nonneg r)

theorem matrixTraceReal_mono [DecidableEq ι] (r : Nat) {A B : Matrix ι ι ℂ} (hAB : A ≤ B) :
    matrixTraceReal r A ≤ matrixTraceReal r B := by
  have h := matrixTraceReal_nonneg r (sub_nonneg.mpr hAB)
  rw [matrixTraceReal_sub] at h
  linarith

theorem normalizedTrace_nonneg {d : Nat} (X : CMatrix d) (hX : 0 ≤ X) :
    0 ≤ normalizedTrace X := by
  have hpsd : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hX
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [normalizedTrace_re]
    exact div_nonneg (by
      rw [Matrix.trace, Complex.re_sum]
      exact sum_nonneg fun i _ => (Complex.nonneg_iff.mp hpsd.diag_nonneg).1) (Nat.cast_nonneg d)
  · rw [normalizedTrace, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
      Matrix.trace, Complex.im_sum]
    have him : ∀ i : Fin d, (X i i).im = 0 := fun i =>
      (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).2.symm
    simp [Matrix.diag, him]

theorem normalizedTrace_re_mono {d : Nat} {A B : CMatrix d} (hAB : A ≤ B) :
    (normalizedTrace A).re ≤ (normalizedTrace B).re := by
  simpa only [normalizedTrace_re] using matrixTraceReal_mono d hAB

theorem normalizedTrace_mul_nonneg {d : Nat} (X Y : CMatrix d) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ normalizedTrace (X * Y) := by
  have hsq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX
  have hsa : IsSelfAdjoint (CFC.sqrt X) := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hconj : 0 ≤ CFC.sqrt X * Y * CFC.sqrt X := by
    have := star_left_conjugate_nonneg hY (CFC.sqrt X)
    rwa [hsa.star_eq] at this
  have htr : normalizedTrace (X * Y) = normalizedTrace (CFC.sqrt X * Y * CFC.sqrt X) := by
    calc normalizedTrace (X * Y)
        = normalizedTrace ((CFC.sqrt X * CFC.sqrt X) * Y) := by rw [hsq]
      _ = normalizedTrace (CFC.sqrt X * (CFC.sqrt X * Y)) := by rw [Matrix.mul_assoc]
      _ = normalizedTrace ((CFC.sqrt X * Y) * CFC.sqrt X) := normalizedTrace_mul_comm _ _
  rw [htr]
  exact normalizedTrace_nonneg _ hconj

theorem normalizedTrace_mul_re_mono {d : Nat} {X A B : CMatrix d} (hX : 0 ≤ X) (hAB : A ≤ B) :
    (normalizedTrace (X * A)).re ≤ (normalizedTrace (X * B)).re := by
  have h := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg X (B - A) hX (sub_nonneg.mpr hAB))).1
  rw [mul_sub, normalizedTrace_sub, Complex.sub_re] at h
  linarith

section RectDeriv
open scoped Matrix.Norms.Frobenius

noncomputable def matrixTraceRealCLM (r : Nat) : Matrix ι ι ℂ →L[ℝ] ℝ :=
  ({ toFun := matrixTraceReal r
     map_add' := matrixTraceReal_add r
     map_smul' := fun c A => matrixTraceReal_real_smul r c A } :
    Matrix ι ι ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem matrixTraceReal_hasDerivAt (r : Nat) {A : ℝ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} {s : ℝ}
    (hA : HasDerivAt A B s) :
    HasDerivAt (fun t => matrixTraceReal r (A t)) (matrixTraceReal r B) s := by
  simpa only [matrixTraceRealCLM, LinearMap.coe_toContinuousLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, Function.comp_def] using
    (matrixTraceRealCLM (ι := ι) r).hasFDerivAt.comp_hasDerivAt s hA

end RectDeriv

end RectBasic

/-! ## Block Reindexing & Double Blocks -/

section Blocks
variable (d : Nat)

noncomputable def matrixSumReindex :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ ≃⋆ₐ[ℝ] CMatrix (d + d) where
  __ := Matrix.reindexAlgEquiv ℝ ℂ finSumFinEquiv
  map_smul' _ _ := rfl
  map_star' A := (Matrix.conjTranspose_reindex finSumFinEquiv finSumFinEquiv A).symm

noncomputable def matrixDoubleBlocks (A B C D : CMatrix d) : CMatrix (d + d) :=
  matrixSumReindex d (Matrix.fromBlocks A B C D)

theorem matrixDoubleBlocks_star (A B C D : CMatrix d) :
    star (matrixDoubleBlocks d A B C D) = matrixDoubleBlocks d (star A) (star C) (star B) (star D) := by
  rw [matrixDoubleBlocks, ← map_star, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]
  rfl

theorem matrixDoubleBlocks_one : matrixDoubleBlocks d 1 0 0 1 = 1 := by
  rw [matrixDoubleBlocks, Matrix.fromBlocks_one, map_one]

theorem matrixDoubleBlocks_sub (A B C D E F G H : CMatrix d) :
    matrixDoubleBlocks d A B C D - matrixDoubleBlocks d E F G H =
      matrixDoubleBlocks d (A - E) (B - F) (C - G) (D - H) := by
  rw [matrixDoubleBlocks, matrixDoubleBlocks, matrixDoubleBlocks, ← map_sub]
  congr 1
  ext i j
  cases i <;> cases j <;> simp

theorem matrixDoubleBlocks_mul (A B C D E F G H : CMatrix d) :
    matrixDoubleBlocks d A B C D * matrixDoubleBlocks d E F G H =
      matrixDoubleBlocks d (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  rw [matrixDoubleBlocks, matrixDoubleBlocks, ← map_mul, Matrix.fromBlocks_multiply]; rfl

theorem matrixDoubleBlocks_hsNorm_sq [NeZero d] (A B C D : CMatrix d) :
    hsNorm (matrixDoubleBlocks d A B C D) ^ 2 =
      (hsNorm A ^ 2 + hsNorm B ^ 2 + hsNorm C ^ 2 + hsNorm D ^ 2) / 2 := by
  rw [← rectHSNorm_eq_hsNorm, matrixDoubleBlocks]
  have h1 : rectHSNorm (d + d) (matrixSumReindex d (Matrix.fromBlocks A B C D)) =
      rectHSNorm (d + d) (Matrix.fromBlocks A B C D) :=
    rectHSNorm_reindex (d + d) finSumFinEquiv finSumFinEquiv _
  rw [h1, rectHSNorm_sq, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hsNorm_sq, Finset.sum_add_distrib]
  push_cast
  ring

end Blocks

/-! ## Operator Norm & Submultiplicativity -/

section OpNorm
open scoped Matrix.Norms.L2Operator

noncomputable def matrixOpNorm {d : Nat} (A : CMatrix d) : ℝ := ‖A‖

section OpBasic
variable {d : Nat}

theorem matrixOpNorm_nonneg (A : CMatrix d) : 0 ≤ matrixOpNorm A := norm_nonneg A
@[simp] theorem matrixOpNorm_zero : matrixOpNorm (0 : CMatrix d) = 0 := norm_zero
@[simp] theorem matrixOpNorm_neg (A : CMatrix d) : matrixOpNorm (-A) = matrixOpNorm A := norm_neg A
theorem matrixOpNorm_add_le (A B : CMatrix d) : matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B :=
  norm_add_le A B
theorem matrixOpNorm_mul_le (A B : CMatrix d) : matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B :=
  norm_mul_le A B
@[simp] theorem matrixOpNorm_smul (c : ℂ) (A : CMatrix d) : matrixOpNorm (c • A) = ‖c‖ * matrixOpNorm A :=
  norm_smul c A
@[simp] theorem matrixOpNorm_star (A : CMatrix d) : matrixOpNorm (star A) = matrixOpNorm A :=
  norm_star A
theorem matrixOpNorm_one_le : matrixOpNorm (1 : CMatrix d) ≤ 1 := by
  by_cases hd : d = 0
  · subst hd
    have h1 : (1 : CMatrix 0) = 0 := Subsingleton.elim _ _
    simp [matrixOpNorm, h1]
  · haveI : NeZero d := ⟨hd⟩
    rw [matrixOpNorm, norm_one]

theorem matrixOpNorm_unitary_le (U : UnitaryMatrix d) : matrixOpNorm U.val ≤ 1 := by
  have h : matrixOpNorm U.val ^ 2 = matrixOpNorm (star U.val * U.val) := by
    rw [matrixOpNorm, matrixOpNorm, CStarRing.norm_star_mul_self, sq]
  rw [Unitary.coe_star_mul_self] at h
  have h1 := matrixOpNorm_one_le (d := d)
  nlinarith [matrixOpNorm_nonneg U.val]

end OpBasic

theorem rectHSNorm_mul_le_left {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (r : Nat) (A : Matrix ι ι ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (A * X) ≤ ‖A‖ * rectHSNorm r X := by
  have hcol : ∀ j : κ, ∑ i, ‖(A * X) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖X i j‖ ^ 2 := by
    intro j
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => X i j)
    have hv : ‖(Matrix.toEuclideanLin A) v‖ ≤ ‖A‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm v
    have hLHS : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 = ∑ i, ‖(A * X) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hRHS : ‖v‖ ^ 2 = ∑ i, ‖X i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin A) v), norm_nonneg A, norm_nonneg v]
  have hsq : rectHSNorm r (A * X) ^ 2 ≤ (‖A‖ * rectHSNorm r X) ^ 2 := by
    rw [rectHSNorm_sq, mul_pow, rectHSNorm_sq, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    rw [Finset.sum_comm (s := univ) (t := univ) (f := fun i j => ‖(A * X) i j‖ ^ 2),
      Finset.sum_comm (s := univ) (t := univ) (f := fun i j => ‖X i j‖ ^ 2), Finset.mul_sum]
    exact sum_le_sum fun j _ => hcol j
  nlinarith [rectHSNorm_nonneg r (A * X), mul_nonneg (norm_nonneg A) (rectHSNorm_nonneg r X)]

theorem rectHSNorm_mul_le_right {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : Nat) (X : Matrix ι κ ℂ) (A : Matrix κ κ ℂ) :
    rectHSNorm r (X * A) ≤ rectHSNorm r X * ‖A‖ := by
  rw [← rectHSNorm_conjTranspose, Matrix.conjTranspose_mul, mul_comm]
  calc rectHSNorm r (Aᴴ * Xᴴ)
      ≤ ‖Aᴴ‖ * rectHSNorm r Xᴴ := rectHSNorm_mul_le_left r Aᴴ Xᴴ
    _ = ‖A‖ * rectHSNorm r X := by rw [← Matrix.star_eq_conjTranspose, norm_star, rectHSNorm_conjTranspose]

theorem hsNorm_mul_le_left {d : Nat} (A B : CMatrix d) : hsNorm (A * B) ≤ matrixOpNorm A * hsNorm B :=
  rectHSNorm_mul_le_left d A B

theorem hsNorm_mul_le_right {d : Nat} (A B : CMatrix d) : hsNorm (A * B) ≤ hsNorm A * matrixOpNorm B :=
  rectHSNorm_mul_le_right d A B

theorem hsNorm_le_matrixOpNorm {d : Nat} [NeZero d] (A : CMatrix d) : hsNorm A ≤ matrixOpNorm A := by
  simpa [hsNorm_one] using hsNorm_mul_le_left A 1

theorem matrix_positive_contraction_mul_self_le_one {d : Nat} {X : CMatrix d}
    (hX : 0 ≤ X) (hX1 : X ≤ 1) : X * X ≤ 1 := by
  have hsq : CFC.sqrt X * CFC.sqrt X = X := CFC.sqrt_mul_sqrt_self X hX
  have hsa : IsSelfAdjoint (CFC.sqrt X) := (CFC.sqrt_nonneg X).isSelfAdjoint
  have hc : Commute (CFC.sqrt X) (1 - X) := by
    apply Commute.sub_right (Commute.one_right _)
    show CFC.sqrt X * X = X * CFC.sqrt X
    calc CFC.sqrt X * X
        = CFC.sqrt X * (CFC.sqrt X * CFC.sqrt X) := by rw [hsq]
      _ = (CFC.sqrt X * CFC.sqrt X) * CFC.sqrt X := by rw [Matrix.mul_assoc]
      _ = X * CFC.sqrt X := by rw [hsq]
  have hconj := star_left_conjugate_nonneg (sub_nonneg.mpr hX1) (CFC.sqrt X)
  rw [hsa.star_eq] at hconj
  have heq : CFC.sqrt X * (1 - X) * CFC.sqrt X = X * (1 - X) := by
    rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hsq]
  rw [heq, mul_sub, mul_one, sub_nonneg] at hconj
  exact hconj.trans hX1

end OpNorm

/-! ## Finite Matrix Hilbert Space, Cauchy–Schwarz, & Mixed Norm -/

def FiniteMatrixHilbert (d : Nat) := CMatrix d

section HilbertSpace
variable (d : Nat)

instance finiteMatrixHilbertAddCommGroup : AddCommGroup (FiniteMatrixHilbert d) :=
  inferInstanceAs (AddCommGroup (CMatrix d))

instance finiteMatrixHilbertModule : Module ℂ (FiniteMatrixHilbert d) :=
  inferInstanceAs (Module ℂ (CMatrix d))

def finiteMatrixHilbertEquiv : CMatrix d ≃ₗ[ℂ] FiniteMatrixHilbert d := LinearEquiv.refl ℂ _

instance finiteMatrixHilbertFiniteDimensional : FiniteDimensional ℂ (FiniteMatrixHilbert d) :=
  FiniteDimensional.of_injective (finiteMatrixHilbertEquiv d).symm.toLinearMap
    (finiteMatrixHilbertEquiv d).symm.injective

variable [NeZero d]

@[reducible] noncomputable def finiteMatrixHilbertInnerCore :
    InnerProductSpace.Core ℂ (FiniteMatrixHilbert d) where
  inner x y :=
    normalizedTrace (star ((finiteMatrixHilbertEquiv d).symm x) * (finiteMatrixHilbertEquiv d).symm y)
  conj_inner_symm x y := by
    change star (normalizedTrace _) = normalizedTrace _
    rw [← normalizedTrace_star, star_mul, star_star]
  re_inner_nonneg x := by
    rw [normalizedTrace_gram, RCLike.re_to_complex, Complex.ofReal_re]
    exact sq_nonneg _
  definite x hx := by
    apply (finiteMatrixHilbertEquiv d).symm.injective
    have hz : hsNorm ((finiteMatrixHilbertEquiv d).symm x) ^ 2 = 0 := by
      rw [normalizedTrace_gram, Complex.ofReal_eq_zero] at hx
      exact hx
    exact (hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hz)
  add_left x y z := by
    rw [map_add, star_add, add_mul, normalizedTrace_add]
  smul_left x y r := by
    rw [map_smul, star_smul, smul_mul_assoc, normalizedTrace_smul]; rfl

noncomputable instance finiteMatrixHilbertNormedAddCommGroup :
    NormedAddCommGroup (FiniteMatrixHilbert d) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := finiteMatrixHilbertInnerCore d)

noncomputable instance finiteMatrixHilbertInnerProductSpace :
    InnerProductSpace ℂ (FiniteMatrixHilbert d) :=
  letI := finiteMatrixHilbertInnerCore d
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (FiniteMatrixHilbert d))

noncomputable instance finiteMatrixHilbertCompleteSpace :
    CompleteSpace (FiniteMatrixHilbert d) :=
  FiniteDimensional.complete ℂ (FiniteMatrixHilbert d)

theorem finiteMatrixHilbert_inner (A B : CMatrix d) :
    inner ℂ (finiteMatrixHilbertEquiv d A) (finiteMatrixHilbertEquiv d B) =
      normalizedTrace (star A * B) := rfl

theorem finiteMatrixHilbert_norm (A : CMatrix d) :
    ‖finiteMatrixHilbertEquiv d A‖ = hsNorm A := by
  change Real.sqrt (normalizedTrace (star A * A)).re = hsNorm A
  rw [normalizedTrace_gram, Complex.ofReal_re, Real.sqrt_sq (hsNorm_nonneg _)]

end HilbertSpace

section PairingAndMixed
open scoped Matrix.Norms.L2Operator
variable {d : Nat}

theorem abs_normalizedTrace_pairing_re_le [NeZero d] (C K : CMatrix d) :
    |(normalizedTrace (star C * K)).re| ≤ hsNorm C * hsNorm K := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (finiteMatrixHilbertEquiv d C) (finiteMatrixHilbertEquiv d K)
  rw [finiteMatrixHilbert_inner, finiteMatrixHilbert_norm, finiteMatrixHilbert_norm] at h
  exact (Complex.abs_re_le_norm _).trans h

theorem norm_normalizedTrace_le_hsNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ hsNorm A := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (finiteMatrixHilbertEquiv d 1) (finiteMatrixHilbertEquiv d A)
  rw [finiteMatrixHilbert_inner, star_one, one_mul, finiteMatrixHilbert_norm,
    finiteMatrixHilbert_norm, hsNorm_one, one_mul] at h
  exact h

theorem norm_normalizedTrace_le_matrixOpNorm [NeZero d] (A : CMatrix d) :
    ‖normalizedTrace A‖ ≤ matrixOpNorm A :=
  (norm_normalizedTrace_le_hsNorm A).trans (hsNorm_le_matrixOpNorm A)

theorem matrix_commutator_star {U F : CMatrix d} (hU : IsSelfAdjoint U) (hF : IsSelfAdjoint F) :
    star (U * F - F * U) = -(U * F - F * U) := by
  rw [star_sub, star_mul, star_mul, hU.star_eq, hF.star_eq, neg_sub]

theorem abs_normalizedTrace_commutator_pairing_le [NeZero d] {U F D : CMatrix d}
    (hU : IsSelfAdjoint U) (hF : IsStarProjection F) (hD : IsSelfAdjoint D) :
    |(normalizedTrace ((U * F - F * U) * D)).re| ≤
      hsNorm (U * F - F * U) * hsNorm (F * D - D * F) := by
  have hFsa : IsSelfAdjoint F := hF.isSelfAdjoint
  have hFF : F * F = F := hF.isIdempotentElem.eq
  have hoff : (U * F - F * U) = (1 - F) * (U * F - F * U) * F + F * (U * F - F * U) * (1 - F) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hFF]
    have hFFU : F * (F * U) = F * U := by rw [← mul_assoc, hFF]
    have hFFUF : F * (F * (U * F)) = F * (U * F) := by rw [← mul_assoc, hFF]
    rw [hFFU, hFFUF]
    abel
  have hpair : normalizedTrace ((U * F - F * U) * D) =
      normalizedTrace ((U * F - F * U) * (F * D * (1 - F) + (1 - F) * D * F)) := by
    conv_lhs => rw [hoff]
    rw [add_mul, normalizedTrace_add, mul_add, normalizedTrace_add]
    congr 1
    · calc normalizedTrace ((1 - F) * (U * F - F * U) * F * D)
          = normalizedTrace ((1 - F) * ((U * F - F * U) * (F * D))) := by simp only [mul_assoc]
        _ = normalizedTrace (((U * F - F * U) * (F * D)) * (1 - F)) := normalizedTrace_mul_comm _ _
        _ = normalizedTrace ((U * F - F * U) * (F * D * (1 - F))) := by simp only [mul_assoc]
    · calc normalizedTrace (F * (U * F - F * U) * (1 - F) * D)
          = normalizedTrace (F * ((U * F - F * U) * ((1 - F) * D))) := by simp only [mul_assoc]
        _ = normalizedTrace (((U * F - F * U) * ((1 - F) * D)) * F) := normalizedTrace_mul_comm _ _
        _ = normalizedTrace ((U * F - F * U) * ((1 - F) * D * F)) := by simp only [mul_assoc]
  have hFD : hsNorm (F * D * (1 - F) + (1 - F) * D * F) = hsNorm (F * D - D * F) := by
    set X := F * D * (1 - F)
    set Y := (1 - F) * D * F
    have hXY : F * D - D * F = X - Y := by
      simp only [X, Y, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel
    have horth : normalizedTrace (star X * Y) = 0 := by
      simp only [X, Y, star_mul, hFsa.star_eq, hD.star_eq, star_sub, star_one]
      rw [normalizedTrace_mul_comm _ ((1 - F) * D * F)]
      have hz : F * (1 - F) = 0 := by rw [mul_sub, mul_one, hFF, sub_self]
      rw [mul_assoc ((1 - F) * D), ← mul_assoc F (1 - F), hz, zero_mul, mul_zero,
        normalizedTrace_zero]
    have horth2 : normalizedTrace (star Y * X) = 0 := by
      have := congrArg star horth
      rw [← normalizedTrace_star, star_mul, star_star, star_zero] at this
      exact this
    have hsq : hsNorm (X + Y) ^ 2 = hsNorm (X - Y) ^ 2 := by
      have h1 : normalizedTrace (star (X + Y) * (X + Y)) =
          normalizedTrace (star X * X) + normalizedTrace (star Y * Y) := by
        rw [star_add, add_mul, mul_add, mul_add, normalizedTrace_add, normalizedTrace_add,
          normalizedTrace_add, horth, horth2]; ring
      have h2 : normalizedTrace (star (X - Y) * (X - Y)) =
          normalizedTrace (star X * X) + normalizedTrace (star Y * Y) := by
        rw [star_sub, sub_mul, mul_sub, mul_sub, normalizedTrace_sub, normalizedTrace_sub,
          normalizedTrace_sub, horth, horth2]; ring
      have h3 : ((hsNorm (X + Y) ^ 2 : ℝ) : ℂ) = ((hsNorm (X - Y) ^ 2 : ℝ) : ℂ) := by
        rw [← normalizedTrace_gram, ← normalizedTrace_gram, h1, h2]
      exact_mod_cast h3
    rw [hXY]
    nlinarith [hsNorm_nonneg (X + Y), hsNorm_nonneg (X - Y)]
  rw [hpair]
  have hstar : -(U * F - F * U) = star (U * F - F * U) := (matrix_commutator_star hU hFsa).symm
  have hneg : |(normalizedTrace ((U * F - F * U) * (F * D * (1 - F) + (1 - F) * D * F))).re| =
      |(normalizedTrace (star (U * F - F * U) * (F * D * (1 - F) + (1 - F) * D * F))).re| := by
    rw [← hstar, neg_mul, ← neg_one_smul ℂ, normalizedTrace_smul]
    simp [abs_neg]
  rw [hneg, ← hFD]
  exact abs_normalizedTrace_pairing_re_le _ _

variable [NeZero d]

noncomputable def matrixMapToHilbert (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    CMatrix d →L[ℂ] FiniteMatrixHilbert d :=
  ((finiteMatrixHilbertEquiv d).toLinearMap.comp F).toContinuousLinearMap

@[simp] theorem matrixMapToHilbert_apply (F : CMatrix d →ₗ[ℂ] CMatrix d) (X : CMatrix d) :
    matrixMapToHilbert F X = finiteMatrixHilbertEquiv d (F X) := rfl

noncomputable def matrixMixedNorm (F : CMatrix d →ₗ[ℂ] CMatrix d) : ℝ := ‖matrixMapToHilbert F‖

theorem matrixMixedNorm_nonneg (F : CMatrix d →ₗ[ℂ] CMatrix d) : 0 ≤ matrixMixedNorm F := by
  unfold matrixMixedNorm
  exact norm_nonneg (matrixMapToHilbert F)

theorem hsNorm_apply_le_matrixMixedNorm (F : CMatrix d →ₗ[ℂ] CMatrix d) (X : CMatrix d) :
    hsNorm (F X) ≤ matrixMixedNorm F * matrixOpNorm X := by
  simpa only [matrixMixedNorm, matrixOpNorm, matrixMapToHilbert_apply, finiteMatrixHilbert_norm] using
    (matrixMapToHilbert F).le_opNorm X

theorem matrixMixedNorm_le (F : CMatrix d →ₗ[ℂ] CMatrix d) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ X, hsNorm (F X) ≤ C * matrixOpNorm X) : matrixMixedNorm F ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro X
  simpa only [matrixOpNorm, matrixMapToHilbert_apply, finiteMatrixHilbert_norm] using hF X

theorem matrixMixedNorm_le_of_unit_bound (F : CMatrix d →ₗ[ℂ] CMatrix d) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ X, matrixOpNorm X ≤ 1 → hsNorm (F X) ≤ C) : matrixMixedNorm F ≤ C := by
  apply matrixMixedNorm_le F C hC
  intro X
  by_cases hX : matrixOpNorm X = 0
  · have hX0 : X = 0 := norm_eq_zero.mp hX
    simp [hX0]
  · have hpos : 0 < matrixOpNorm X := lt_of_le_of_ne (matrixOpNorm_nonneg X) (Ne.symm hX)
    let c : ℂ := ((matrixOpNorm X)⁻¹ : ℝ)
    have hnorm : matrixOpNorm (c • X) ≤ 1 := by
      rw [matrixOpNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    have h1 := hF (c • X) hnorm
    rw [map_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_le_iff₀ hpos] at h1
    linarith

theorem exists_matrixMixedNorm_maximizer (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    ∃ X : CMatrix d, matrixOpNorm X ≤ 1 ∧ hsNorm (F X) = matrixMixedNorm F := by
  let S : Set (CMatrix d) := Metric.closedBall (0 : CMatrix d) 1
  have hcomp : IsCompact S := isCompact_closedBall 0 1
  have hne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcont : ContinuousOn (fun X => hsNorm (F X)) S := by
    have : (fun X => hsNorm (F X)) = fun X => ‖matrixMapToHilbert F X‖ := by
      ext X; simp [finiteMatrixHilbert_norm]
    rw [this]
    exact (matrixMapToHilbert F).continuous.norm.continuousOn
  obtain ⟨X, hXS, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hX1 : matrixOpNorm X ≤ 1 := by simpa [S, matrixOpNorm] using hXS
  refine ⟨X, hX1, le_antisymm ?_ ?_⟩
  · exact (hsNorm_apply_le_matrixMixedNorm F X).trans
      (mul_le_of_le_one_right (matrixMixedNorm_nonneg F) hX1)
  · exact matrixMixedNorm_le_of_unit_bound F (hsNorm (F X)) (hsNorm_nonneg _)
      fun Y hY => hmax (by simpa [S, matrixOpNorm] using hY)

end PairingAndMixed

/-! ## Hilbert-Space Operator Helpers & Compat Shims -/

section HilbertHelpers

theorem operator_re_inner_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (inner ℂ x (A x)).re ≤ (inner ℂ x (B x)).re := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hAB)
  have hre := hpos.2 x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply,
    inner_sub_left, RCLike.re_to_complex, Complex.sub_re] at hre
  have h1 : (inner ℂ (B x) x).re = (inner ℂ x (B x)).re := by
    have := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x (B x))
    rw [Complex.conj_re] at this
    exact this
  have h2 : (inner ℂ (A x) x).re = (inner ℂ x (A x)).re := by
    have := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) x (A x))
    rw [Complex.conj_re] at this
    exact this
  linarith

theorem positive_operator_apply_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : 0 ≤ A) (K : ℝ) (hK : 0 ≤ K) (hbound : ‖A‖ ≤ K) (x : H) :
    ‖A x‖ ^ 2 ≤ K * (inner ℂ x (A x)).re := by
  set S : H →L[ℂ] H := CFC.sqrt A
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA
  have hsa : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hnorm_sq : ‖S‖ ^ 2 = ‖A‖ := by
    have := CStarRing.norm_star_mul_self (x := S)
    rw [hsa.star_eq, hsq, ← sq] at this
    exact this.symm
  have hinner : (inner ℂ x (A x)).re = ‖S x‖ ^ 2 := by
    have hsym : inner ℂ (S x) (S x) = inner ℂ x (S (S x)) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa) x (S x)
    calc (inner ℂ x (A x)).re
        = (inner ℂ x ((S * S) x)).re := by rw [hsq]
      _ = (inner ℂ x (S (S x))).re := rfl
      _ = (inner ℂ (S x) (S x)).re := by rw [← hsym]
      _ = ‖S x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (S x)
  have hAx : A x = S (S x) := by rw [← hsq]; rfl
  rw [hinner, hAx]
  calc ‖S (S x)‖ ^ 2
      ≤ (‖S‖ * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
    _ = ‖A‖ * ‖S x‖ ^ 2 := by rw [mul_pow, hnorm_sq]
    _ ≤ K * ‖S x‖ ^ 2 := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

noncomputable def restrictOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {S : Submodule ℂ H} (h : ∀ x ∈ S, T x ∈ S) : S →L[ℂ] S :=
  LinearMap.mkContinuous
    (T.toLinearMap.restrict h)
    ‖T‖
    (fun x => by simpa using T.le_opNorm x.1)

theorem negPart_mem_closed {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : StarSubalgebra ℂ A} [IsClosed (S : Set A)] {a : A} (ha : a ∈ S) (hs : IsSelfAdjoint a) :
    a⁻ ∈ S := by
  let x : S := ⟨a, ha⟩
  have hx : IsSelfAdjoint x := Subtype.ext hs
  have he : S.subtype (cfc (·⁻ : ℝ → ℝ) x) = cfc (·⁻ : ℝ → ℝ) a :=
    S.subtype.map_cfc (·⁻ : ℝ → ℝ) x (by fun_prop) continuous_subtype_val hx hs
  rw [CFC.negPart_def, cfcₙ_eq_cfc, ← he]
  exact (cfc (·⁻ : ℝ → ℝ) x).property

end HilbertHelpers

end MIPStar.Connes.MatrixKit

/-! ## Scoped CStarAlgebra Compatibility & AltPort Namespace Re-exports -/

namespace MIPStar.Connes.AltPort.CPCompat
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
scoped instance operatorCStarAlgebra (d : Nat) : CStarAlgebra (MIPStar.Connes.MatrixKit.CMatrix d) := {}
end
end MIPStar.Connes.AltPort.CPCompat

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  CMatrix UnitaryMatrix normalizedTrace hsNorm
  hsNorm_nonneg hsNorm_zero hsNorm_neg hsNorm_sq hsNorm_sub_comm hsNorm_smul hsNorm_real_smul
  hsNorm_conjTranspose trace_gram_re trace_gram_eq normalizedTrace_re normalizedTrace_zero
  normalizedTrace_add normalizedTrace_sub normalizedTrace_smul normalizedTrace_real_smul
  normalizedTrace_star normalizedTrace_mul_comm normalizedTrace_sum normalizedTrace_gram
  normalizedTrace_one hsNorm_one hsNorm_eq_zero_iff hsNorm_add_le hsNorm_add_sq_le_two
  hsNorm_unitary_mul hsNorm_mul_unitary
  unitaryDist unitaryLength unitaryDist_nonneg unitaryDist_comm unitaryDist_self
  unitaryDist_triangle unitaryDist_mul_left unitaryDist_mul_right unitaryDist_eq_length
  unitaryDist_le_two unitaryLength_neg_one
  matrixTraceReal rectHSNorm rectHSNorm_nonneg rectHSNorm_zero rectHSNorm_sq rectHSNorm_neg
  rectHSNorm_sub_comm rectHSNorm_smul rectHSNorm_conjTranspose rectHSNorm_eq_hsNorm
  rectHSNorm_eq_zero_iff rectHSNorm_add_le rectHSNorm_add_sq_le rectHSNorm_sub_sq_le
  rect_trace_gram_re rectHSNorm_eq_sqrt_gram
  matrixTraceReal_zero matrixTraceReal_add matrixTraceReal_sub matrixTraceReal_sum
  matrixTraceReal_real_smul matrixTraceReal_mul_comm matrixTraceReal_conjTranspose
  matrixTraceReal_gram matrixTraceReal_finalGram rectHSNorm_sub_sq rectHSNorm_sub_sq_hermitian
  rectHSNorm_unitary_mul rectHSNorm_mul_unitary rectHSNorm_two_unitaries rectHSNorm_reindex
  matrixTraceReal_nonneg matrixTraceReal_mono normalizedTrace_nonneg normalizedTrace_re_mono
  normalizedTrace_mul_nonneg normalizedTrace_mul_re_mono matrixTraceRealCLM matrixTraceReal_hasDerivAt
  matrixSumReindex matrixDoubleBlocks matrixDoubleBlocks_star matrixDoubleBlocks_one
  matrixDoubleBlocks_sub matrixDoubleBlocks_mul matrixDoubleBlocks_hsNorm_sq
  matrixOpNorm matrixOpNorm_nonneg matrixOpNorm_zero matrixOpNorm_neg matrixOpNorm_add_le
  matrixOpNorm_mul_le matrixOpNorm_smul matrixOpNorm_star matrixOpNorm_one_le matrixOpNorm_unitary_le
  rectHSNorm_mul_le_left rectHSNorm_mul_le_right hsNorm_mul_le_left hsNorm_mul_le_right
  hsNorm_le_matrixOpNorm matrix_positive_contraction_mul_self_le_one
  FiniteMatrixHilbert finiteMatrixHilbertEquiv
  finiteMatrixHilbert_inner finiteMatrixHilbert_norm
  abs_normalizedTrace_pairing_re_le norm_normalizedTrace_le_hsNorm norm_normalizedTrace_le_matrixOpNorm
  matrix_commutator_star abs_normalizedTrace_commutator_pairing_le
  matrixMapToHilbert matrixMapToHilbert_apply matrixMixedNorm matrixMixedNorm_nonneg
  hsNorm_apply_le_matrixMixedNorm matrixMixedNorm_le matrixMixedNorm_le_of_unit_bound
  exists_matrixMixedNorm_maximizer
  operator_re_inner_mono positive_operator_apply_norm_sq_le restrictOperator negPart_mem_closed
)
end MIPStar.Connes.AltPort
