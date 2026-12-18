module

public import Connes.MatrixSupport.Trace
public import Connes.Charge.Weak

/-!
# Compression with a weighted perturbation estimate

Adapt the cap argument of Charge.Weak.  The low-space perturbation
uses Young's inequality with coefficients four and four thirds.
A half-rank estimate with a small gap needs only a factor four.
-/
@[expose] public section
namespace MIPStar.Connes.Quota
open MIPStar.Connes.MatrixSupport

open AltPort Charge
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m n h : ℕ} {E : Fin n → CMatrix m} {g b : ℝ} {v : Fin h → UnitaryMatrix m}
variable {A P X D : CMatrix m}

private theorem young (X Y : CMatrix m) :
    hsNorm (X+Y)^2 ≤ 4*hsNorm X^2 + 4/3*hsNorm Y^2 := by
  linarith only [pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le X Y) 2,
    sq_nonneg (3 * hsNorm X - hsNorm Y)]

private theorem above (v : Fin h → UnitaryMatrix m) (X Y : CMatrix m) :
    matrixCoordinateEnergy v (X+Y) ≤
      4*matrixCoordinateEnergy v X + 4/3*matrixCoordinateEnergy v Y := by
  have hj (j : Fin h) :
      hsNorm ((v j).val * (X + Y) - (X + Y) * (v j).val) ^ 2 ≤
      4 * hsNorm ((v j).val * X - X * (v j).val) ^ 2 +
      4/3 * hsNorm ((v j).val * Y - Y * (v j).val) ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
    exact young _ _
  have he := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j) (lazyMarkovWeight_nonneg h)
  simpa only [matrixCoordinateEnergy, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_add, mul_left_comm (lazyMarkovWeight h) 4,mul_left_comm (lazyMarkovWeight h) (4/3)] using he

theorem perturb [NeZero h] (v : Fin h → UnitaryMatrix m) (X Y : CMatrix m) :
    matrixCoordinateEnergy v Y ≤ 4*matrixCoordinateEnergy v X + 4/3*hsNorm (X-Y)^2 := by
  have he := above v X (Y-X)
  rw [add_comm,sub_add_cancel] at he
  have hh := matrixIntertwiningEnergy_le_hsNorm_sq m v v (Y-X)
  rw [matrixIntertwiningEnergy_eq_coordinate, rectHSNorm_eq_hsNorm,hsNorm_sub_comm] at hh
  linarith only [he,hh]

structure Capped (E : Fin n → CMatrix m) (v : Fin h → UnitaryMatrix m) (g b : ℝ) where
  D : Fin n → CMatrix m
  nonneg : ∀ i, 0 ≤ D i
  bound : ∀ i, D i ≤ E i
  mass : (∑ i, (normalizedTrace (D i)).re) ≤ b
  test : ∀ i (X : CMatrix m), 0 ≤ X → E i * X = X → 2 * X.rank ≤ (E i).rank →
    g * hsNorm X ^ 2 ≤ 4 * (matrixCoordinateEnergy v X +
      (normalizedTrace (D i * (X * X))).re)

theorem local_bound [NeZero h] (ha : 0 ≤ A) (hp : IsStarProjection P) (he : A*P = A)
    (hg : g ≤ 1/6) (ht : ∀ X, Test P X → g * hsNorm X^2 ≤ matrixCoordinateEnergy v X +
      (normalizedTrace (A * (X * X))).re)
    (hx : Test P X) : g * hsNorm X^2 ≤
      4 * (matrixCoordinateEnergy v X + (normalizedTrace (cap A * (X * X))).re) := by
  let R := 1-high A
  let Y := R*X*R
  have hh := ht Y (compress_test ha hp he hx)
  have hv := perturb v X Y
  have hq : hsNorm X^2 = hsNorm Y^2 + hsNorm (X-Y)^2 := split (high_proj ha).one_sub hx.1
  rw [hq,mul_add]
  have h₁ : (normalizedTrace (A * (Y * Y))).re ≤ (normalizedTrace (cap A * (X * X))).re :=
    cap_pair ha hx.1
  have h₂ : hsNorm (X-Y)^2 ≤ 2*(normalizedTrace (cap A * (X * X))).re := controlled ha hx.1
  linarith only [hh,hv,h₁,h₂,mul_le_mul_of_nonneg_right hg (sq_nonneg (hsNorm (X-Y)))]

theorem capped [NeZero m] [NeZero n] [NeZero h] (a : Aggregate E v g b) (hb : 0 < b) (hg : g ≤ 1/6)
    (hp : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1) :
    Nonempty (Capped E v g b) := by
  obtain ⟨D,hd,hm,ht⟩ := uncapped a hb
  let A := fun i => E i * D * E i
  have ha (i) : 0 ≤ A i := FineCut.sandwich_pos (hp i) hd
  have he (i) : A i * E i = A i := by
    unfold A
    rw [mul_assoc,(hp i).isIdempotentElem.eq]
  refine ⟨⟨fun i => cap (A i),fun i => cap_pos (ha i),
    fun i => cap_support (ha i) (hp i) (he i),(total hd hp hs).trans hm,?_⟩⟩
  intro i X hX hl hr
  refine local_bound (ha i) (hp i) (he i) hg ?_ ⟨hX,hl,hr⟩
  intro Y hy
  have hh := ht i Y hy
  rw [repackage (hp i) hy] at hh
  exact hh

end MIPStar.Connes.Quota
