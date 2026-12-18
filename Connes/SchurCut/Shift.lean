module

public import Connes.SchurCut.Scalar

@[expose] public section
/-!
# Compression to the complement of the test

For Q = 1−P and E = 1−K/2 complete the square with E⁻¹.
Then K/2−P ≤ Q(E⁻¹−1)Q. Only the complement of P is charged.
-/
namespace MIPStar.Connes.SchurCut
open ThomGame.Analysis
open Refine (cap)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} {A P B : CMatrix d} {s : ℝ}

theorem complement (hp : IsStarProjection P) (ha : IsSelfAdjoint A) (hb : 0 ≤ B)
    (hid : (1-A)*B = 1) :
    A-P ≤ (1-P)*(B-1)*(1-P) := by
  have he : IsSelfAdjoint (1-A) := (zero_le_one : (0:CMatrix d) ≤ 1).isSelfAdjoint.sub ha
  have hi := congrArg star hid
  rw [star_mul,he.star_eq,hb.isSelfAdjoint.star_eq,star_one] at hi
  have hc := star_left_conjugate_nonneg hb (1-A-(1-P))
  rw [star_sub,he.star_eq,hp.one_sub.isSelfAdjoint.star_eq,
    sub_mul,hid,sub_mul,one_mul,mul_sub,mul_assoc (1-P) B (1-A),hi,mul_one] at hc
  rw [← sub_nonneg,mul_sub (1-P) B 1,mul_one,sub_mul,hp.one_sub.isIdempotentElem.eq]
  convert hc using 1
  abel

theorem shift (hd : 0 ≤ A) (hu : A*A ≤ 1) (hp : IsStarProjection P) (hs : s ≤ 1/16) :
    (1/2:ℝ) • keep A s - P ≤ (1-P)*((8/5:ℝ) • (cap A s * cap A s))*(1-P) := by
  have ha := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (keep_pos A s)).isSelfAdjoint
  have hc := star_left_conjugate_le_conjugate (inverse_le hd hu hs) (1-P)
  rw [hp.one_sub.isSelfAdjoint.star_eq] at hc
  exact (complement hp ha (inverse_nonneg hd hu s) (inverse_id hd hu s)).trans hc

end
end MIPStar.Connes.SchurCut
