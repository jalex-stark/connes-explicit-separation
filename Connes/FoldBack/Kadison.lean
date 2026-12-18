module

public import Connes.Gauge.Clip
public import Connes.HalfStack.Stage
public import Connes.Charge.Compress

@[expose] public section
/-! A subunital version of the abelian Kadison argument in Gauge.
The missing mass at the identity contributes one extra square. -/
namespace MIPStar.Connes.FoldBack
open ThomGame.Analysis Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {X : CMatrix d} {U : Fin h → UnitaryMatrix d}
variable {β γ ν a e : ℝ} {c : Channel U β} {s : Aperture.Seed c n γ ν}

theorem kadison {T : CMatrix d →ₗ[ℂ] CMatrix d}
    (ht : ∀ A, 0 ≤ A → 0 ≤ T A) (hu : T 1 ≤ 1) (hx : 0 ≤ X) :
    T X * T X ≤ T (X*X) := by
  have h := hx.isSelfAdjoint
  let V := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  let P := fun i => T (face V i)
  let Y := T X
  have h₁ : ∑ i, P i = T 1 := by rw [show (∑ i, P i) = T (∑ i, face V i) from (map_sum _ _ _).symm,total]
  have h₂ : ∑ i, x i • P i = Y := (map_combine V x T).symm.trans (congrArg T (diagonal h))
  have h₃ : ∑ i, (x i)^2 • P i = T (X * X) := by
    refine (map_combine V (fun i => x i ^ 2) T).symm.trans ?_
    rw [←combine_sq]
    exact congrArg T (congrArg₂ (· * ·) (diagonal h) (diagonal h))
  have hs (i) :
      0 ≤ (x i)^2 • P i - (x i • P i) * Y - Y * (x i • P i) + Y * P i * Y := by
    have he := star_left_conjugate_nonneg (ht _ (proj V i).nonneg)
      (x i • (1:CMatrix d) - Y)
    have hy : star Y = Y := (ht _ hx).isSelfAdjoint.star_eq
    simp only [star_sub,star_smul,star_trivial,star_one,hy,sub_mul,mul_sub,smul_mul_assoc,
      mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul] at he
    simp only [pow_two,smul_mul_assoc,mul_smul_comm,P]
    rw [sub_sub_eq_add_sub] at he
    convert he using 1
    abel
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ←Finset.sum_mul,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,h₁,h₂,h₃] at hsum
  have more := star_left_conjugate_nonneg (sub_nonneg.mpr hu) Y
  rw [show star Y = Y from (ht _ hx).isSelfAdjoint.star_eq,mul_sub,mul_one,sub_mul] at more
  rw [←sub_nonneg]
  convert add_nonneg hsum more using 1
  unfold Y
  abel

variable (r : HalfStack.Stage s j a e)

theorem back_square (i : Fin n) (hx : 0 ≤ X) :
    r.back i X * r.back i X ≤ r.back i (X*X) :=
  kadison (fun _ => r.positive i) ((r.inside i le_rfl).trans (s.proj i).le_one) hx

theorem back_norm (i : Fin n) (hx : 0 ≤ X) :
    hsNorm (r.back i X) ≤ hsNorm X := by
  have he := (normalizedTrace_re_mono (back_square r i hx)).trans
    (r.trace i (Charge.square_pos hx))
  rw [square (r.positive i hx).isSelfAdjoint,square hx.isSelfAdjoint] at he
  exact (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp he

end MIPStar.Connes.FoldBack
