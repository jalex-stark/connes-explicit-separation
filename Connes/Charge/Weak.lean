module

public import Connes.Charge.Aggregate
public import Connes.Charge.Compress

/-!
# Capped estimates on every corner

Apply the uncapped estimate to the compressed test. The compression
does not increase rank and discards only a part controlled by the cap.
-/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m n h : ℕ} {E : Fin n → CMatrix m} {g b : ℝ} {v : Fin h → UnitaryMatrix m}
variable {A P X D : CMatrix m}

theorem repackage (hp : IsStarProjection P) (hx : Test P X) (D : CMatrix m) :
    normalizedTrace (D * (X * X)) = normalizedTrace ((P * D * P) * (X * X)) := by
  have hl := hx.2.1
  have hr := congrArg star hl
  rw [StarMul.star_mul,hx.1.isSelfAdjoint.star_eq,hp.isSelfAdjoint.star_eq] at hr
  rw [mul_assoc (P * D), ←mul_assoc P X X,hl,normalizedTrace_mul_comm (P*D),
    ←mul_assoc (X*X),mul_assoc X X P,hr,normalizedTrace_mul_comm D]

theorem compress_test (ha : 0 ≤ A) (hp : IsStarProjection P) (he : A*P = A)
    (hx : Test P X) : Test P ((1-high A)*X*(1-high A)) := by
  have h := (high_cap ha).trans (cap_support ha hp he)
  have hh := (IsStarProjection.le_iff_mul_eq_right (high_proj ha) hp).mp h
  refine ⟨FineCut.sandwich_pos (high_proj ha).one_sub hx.1,?_,?_⟩
  · rw [←mul_assoc,←mul_assoc,mul_sub P,mul_one,hh,sub_mul,hx.2.1,sub_mul (1:CMatrix m) (high A) X,one_mul]
  · exact (Nat.mul_le_mul_left 2 ((Matrix.rank_mul_le_left ((1-high A)*X) (1-high A)).trans
      (Matrix.rank_mul_le_right (1-high A) X))).trans hx.2.2

theorem local_bound [NeZero h] (ha : 0 ≤ A) (hp : IsStarProjection P) (he : A*P = A)
    (hg : g ≤ 1) (ht : ∀ X, Test P X → g * hsNorm X^2 ≤ matrixCoordinateEnergy v X +
      (normalizedTrace (A * (X * X))).re)
    (hx : Test P X) : g * hsNorm X^2 ≤
      8 * (matrixCoordinateEnergy v X + (normalizedTrace (cap A * (X * X))).re) := by
  let R := 1-high A
  let Y := R*X*R
  have hh := ht Y (compress_test ha hp he hx)
  have hv := matrixIntertwiningEnergy_perturb_le m v v Y X
  rw [matrixIntertwiningEnergy_eq_coordinate,matrixIntertwiningEnergy_eq_coordinate,
    rectHSNorm_eq_hsNorm,hsNorm_sub_comm] at hv
  have hq : hsNorm X^2 = hsNorm Y^2 + hsNorm (X-Y)^2 := split (high_proj ha).one_sub hx.1
  rw [hq,mul_add]
  have h₁ : (normalizedTrace (A * (Y * Y))).re ≤ (normalizedTrace (cap A * (X * X))).re :=
    cap_pair ha hx.1
  have h₂ : hsNorm (X-Y)^2 ≤ 2*(normalizedTrace (cap A * (X * X))).re := controlled ha hx.1
  linarith only [hh,hv,h₁,h₂,mul_le_of_le_one_left (sq_nonneg (hsNorm (X-Y))) hg,
    matrixCoordinateEnergy_nonneg v X,sq_nonneg (hsNorm (X-Y))]

theorem total (hd : 0 ≤ D) (hp : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1) :
    (∑ i, (normalizedTrace (cap (E i * D * E i))).re) ≤ (normalizedTrace D).re := by
  have h₁ (i) : (normalizedTrace (cap (E i * D * E i))).re ≤ (normalizedTrace (E i*D)).re := by
    have hh := normalizedTrace_re_mono (cap_le (FineCut.sandwich_pos (hp i) hd))
    rwa [normalizedTrace_mul_comm _ (E i),←mul_assoc,(hp i).isIdempotentElem.eq] at hh
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)).trans_eq ?_
  rw [←Complex.re_sum,←normalizedTrace_sum,←Finset.sum_mul,hs,one_mul]

theorem weak [NeZero m] [NeZero n] [NeZero h] (a : Aggregate E v g b) (hb : 0 < b) (hg : g ≤ 1)
    (hp : ∀ i, IsStarProjection (E i)) (hs : ∑ i, E i = 1) :
    Nonempty (Remedy.Weak E v g b) := by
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

end MIPStar.Connes.Charge
