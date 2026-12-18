module

public import Connes.Radius.Covariance
public import Connes.Charge.Compress
public import Connes.Vary.Levels

@[expose] public section
/-! A test's covariance is transported exactly. Even for a redundant
family of tests, the total charge is bounded by its value on each
whole block summed once. -/

namespace MIPStar.Connes.Radius

open ThomGame.Analysis Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m : ℕ} {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m} (B : Stack.Column U Q m)

theorem covariance_lift (k : Fin n) (hw : (∑ j, X j * X j) ≤ 1) :
    (∑ j, lift B k (X j * X j)) ≤ Q k := by
  have he := lift_nonneg B k (sub_nonneg.mpr hw)
  unfold lift at he ⊢
  rwa [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,B.final,Matrix.mul_sum,
    Matrix.sum_mul,sub_nonneg] at he

theorem total (i : ι → Fin n) (hx : ∀ j, Charge.Test (B.E (i j)) (X j))
    (hw : (∑ j, X j * X j) ≤ 1)
    (L : Fin n → (CMatrix d →ₗ[ℝ] ℝ)) (hl : ∀ i X, 0 ≤ X → 0 ≤ L i X) :
    (∑ j, L (i j) (lift B (i j) (X j) * lift B (i j) (X j))) ≤ ∑ k, L k (Q k) := by
  simp only [lift_sq B _ (hx _)]
  have hp (k : Fin n) (j : ι) : 0 ≤ L k (lift B k (X j * X j)) :=
    hl k _ (lift_nonneg B k (Charge.square_pos (hx j).1))
  refine (diagonal_sum i _ hp).trans (sum_le_sum fun k _ => ?_)
  rw [←map_sum]
  exact Gauge.mono (hl k) (covariance_lift B k hw)

theorem lift_hs (k : Fin n) {Y : CMatrix m} (hy : Charge.Test (B.E k) Y) :
    hsNorm (lift B k Y)^2 = rectHSNorm d Y^2 := by
  rw [Charge.hs_sq (lift_nonneg B k hy.1),lift_sq B k hy,normalizedTrace_re]
  change matrixTraceReal d (lift B k (Y*Y)) = _
  unfold lift
  rw [matrixTraceReal_mul_comm _ _ (B.J k)ᴴ,←Matrix.mul_assoc,B.initial,←Matrix.mul_assoc,
    hy.2.1,←matrixTraceReal_gram]
  rw [hy.1.isSelfAdjoint.isHermitian.eq]

end MIPStar.Connes.Radius
