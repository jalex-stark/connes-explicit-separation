module

public import Connes.FullCap.Split

@[expose] public section
/-! Cap at four. The coefficients in Quota.Capped and the spectral
gap remain unchanged while the total capped mass drops fourfold. -/
namespace MIPStar.Connes.FullCap
open ThomGame.Analysis Charge
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m n h : ℕ} {E : Fin n → CMatrix m} {g b : ℝ}
    {v : Fin h → UnitaryMatrix m} {A P X : CMatrix m}

theorem local_bound [NeZero h] (ha : 0 ≤ A) (hp : IsStarProjection P) (he : A*P = A)
    (hg : g ≤ 1/6) (ht : ∀ X, Test P X → g * hsNorm X^2 ≤ matrixCoordinateEnergy v X +
      4 * (normalizedTrace (A * (X * X))).re)
    (hx : Test P X) : g * hsNorm X^2 ≤
      4 * (matrixCoordinateEnergy v X + (normalizedTrace (cap A * (X * X))).re) := by
  let R := 1-high A
  let Y := R*X*R
  have hh := ht Y (compress_test ha hp he hx)
  have hv := Quota.perturb v X Y
  have hq : hsNorm X^2 = hsNorm Y^2 + hsNorm (X-Y)^2 := Charge.split (high_proj ha).one_sub hx.1
  rw [hq,mul_add]
  have h₁ : (normalizedTrace (A * (Y * Y))).re + 1/2*hsNorm (X-Y)^2 ≤
      (normalizedTrace (cap A * (X * X))).re := pair ha hx.1
  linarith only [hh,hv,h₁,sq_nonneg (hsNorm (X-Y)),
    mul_le_mul_of_nonneg_right hg (sq_nonneg (hsNorm (X-Y)))]

theorem capped [NeZero m] [NeZero n] [NeZero h] (a : Aggregate E v g (4*b)) (hb : 0 < b)
    (hg : g ≤ 1/6) (hp : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1) :
    Nonempty (Quota.Capped E v g b) := by
  obtain ⟨D,hd,hm,ht⟩ := uncapped a (by positivity)
  let V := (1/4:ℝ) • D
  have hv : 0 ≤ V := smul_nonneg (by norm_num) hd
  have hV : (normalizedTrace V).re ≤ b := by
    rw [show V = _ from rfl,normalizedTrace_real_smul]
    linarith only [hm]
  let A := fun i => E i * V * E i
  have ha (i) : 0 ≤ A i := FineCut.sandwich_pos (hp i) hv
  have he (i) : A i * E i = A i := by
    unfold A
    rw [mul_assoc,(hp i).isIdempotentElem.eq]
  refine ⟨⟨fun i => cap (A i),fun i => cap_pos (ha i),
    fun i => cap_support (ha i) (hp i) (he i),(total hv hp hs).trans hV,?_⟩⟩
  intro i X hX hl hr
  refine local_bound (ha i) (hp i) (he i) hg ?_ ⟨hX,hl,hr⟩
  intro Y hy
  unfold A
  rw [←repackage (hp i) hy V,show V = _ from rfl,smul_mul_assoc,normalizedTrace_real_smul]
  linarith only [ht i Y hy]

end MIPStar.Connes.FullCap
