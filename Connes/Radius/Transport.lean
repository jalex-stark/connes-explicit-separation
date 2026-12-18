module

public import Connes.Radius.Covariance

@[expose] public section
/-! Energy transfer for all tests at once. This refines Stack.Transport
and its adaptation of Gao–Yu–Zhi, ThomGame Analysis,
MatrixALTIntertwiningDefect, revision 714041680d5a7125d0f475d63241e433fce65713.
Multipliers are kept on the right until after the covariance estimate. -/

namespace MIPStar.Connes.Radius

open ThomGame.Analysis Matrix Finset
open Stack (left_partial_sq right_partial_sq inverse_norm)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m}

theorem generator (r : ℕ) (u : UnitaryMatrix d) (v : UnitaryMatrix m)
    {J : Matrix (Fin d) (Fin m) ℂ} {Y : CMatrix m}
    (hJ : IsStarProjection (Jᴴ * J)) (hy : 0 ≤ Y) :
    rectHSNorm r (u.val * (J * Y * Jᴴ) - (J * Y * Jᴴ) * u.val)^2 ≤
      2 * rectHSNorm r (v.val * Y - Y * v.val)^2 +
      4 * rectHSNorm r ((u.val * J - J * v.val) * Y)^2 +
      4 * rectHSNorm r (((u⁻¹).val * J - J * (v⁻¹).val) * Y)^2 := by
  let A := J * (v.val * Y - Y * v.val) * Jᴴ
  let B := (u.val * J - J * v.val) * Y * Jᴴ
  let D := ((u⁻¹).val * J - J * (v⁻¹).val) * Y * Jᴴ
  have he : u.val * (J * Y * Jᴴ) - (J * Y * Jᴴ) * u.val = A + (B - Dᴴ) := by
    have hu : (u⁻¹).val = u.valᴴ := rfl
    have hv : (v⁻¹).val = v.valᴴ := rfl
    simp only [A,B,D,hu,hv,conjTranspose_mul,conjTranspose_sub,conjTranspose_conjTranspose,
      hy.isSelfAdjoint.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  have ha : rectHSNorm r A ^ 2 ≤ rectHSNorm r (v.val * Y - Y * v.val)^2 :=
    (right_partial_sq r hJ _).trans (left_partial_sq r hJ _)
  have hb : rectHSNorm r B ^ 2 ≤ rectHSNorm r ((u.val * J - J * v.val)*Y)^2 :=
    right_partial_sq r hJ _
  have hd : rectHSNorm r Dᴴ ^ 2 ≤ rectHSNorm r (((u⁻¹).val * J - J * (v⁻¹).val)*Y)^2 := by
    rw [rectHSNorm_conjTranspose]
    exact right_partial_sq r hJ _
  rw [he]
  linarith only [ha,hb,hd,rectHSNorm_add_sq_le r A (B-Dᴴ),rectHSNorm_sub_sq_le r B Dᴴ]

variable (B : Stack.Column U Q m)

theorem generator_sum (r : ℕ) (u : UnitaryMatrix d) (v : UnitaryMatrix m)
    (i : ι → Fin n) (hx : ∀ j, 0 ≤ X j) (hw : (∑ j, X j * X j) ≤ 1) :
    (∑ j, rectHSNorm r (u.val * lift B (i j) (X j) - lift B (i j) (X j) * u.val)^2) ≤
      2 * (∑ j, rectHSNorm r (v.val * X j - X j * v.val)^2) +
      8 * (∑ k, rectHSNorm r (u.val * B.J k - B.J k * v.val)^2) := by
  have hJ (k) : IsStarProjection ((B.J k)ᴴ * B.J k) := by rw [B.initial]; exact B.projection k
  have ht := sum_le_sum (s := univ) fun j _ => generator r u v (hJ (i j)) (hx j)
  simp only [sum_add_distrib,←Finset.mul_sum] at ht
  have hb := multiple r (fun k => u.val * B.J k - B.J k * v.val) i hx hw
  have hd := multiple r (fun k => (u⁻¹).val * B.J k - B.J k * (v⁻¹).val) i hx hw
  simp only [inverse_norm r v u] at hd
  unfold lift
  linarith only [ht,hb,hd]

theorem transfer (r : ℕ) (i : ι → Fin n) (hx : ∀ j, 0 ≤ X j)
    (hw : (∑ j, X j * X j) ≤ 1) :
    (∑ j, matrixIntertwiningEnergy r U U (lift B (i j) (X j))) ≤
      2 * (∑ j, matrixIntertwiningEnergy r B.v B.v (X j)) +
      8 * (∑ k, matrixIntertwiningEnergy r B.v U (B.J k)) := by
  have ht := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun a _ => generator_sum B r (U a) (B.v a) i hx hw)) (lazyMarkovWeight_nonneg h)
  simp only [sum_add_distrib,←Finset.mul_sum] at ht
  rw [sum_comm,sum_comm (s := univ) (t := univ)
    (f := fun (a : Fin h) (j : ι) => rectHSNorm r
      ((B.v a).val * X j - X j * (B.v a).val)^2),
    sum_comm (f := fun (a : Fin h) (k : Fin n) => rectHSNorm r
      ((U a).val * B.J k - B.J k * (B.v a).val)^2)] at ht
  simp only [matrixIntertwiningEnergy,←Finset.mul_sum]
  linarith only [ht]

end MIPStar.Connes.Radius
