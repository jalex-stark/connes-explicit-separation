module

public import Connes.FineCut.Second

/-!
# Compressed test images

For a half-rank test p in the second cut, put X = R J(p) R and Y = J(X).
The trace loss at R is at most 2m τp. The loss of overlap at p is at
most twice that plus twice the variance of p. The leakage through 1−S
is still controlled by the *first* threshold.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {a : History U n}
variable {c : Channel U beta} {b : First a c} {p R X : CMatrix d}

theorem sandwich_pos (hR : IsStarProjection R) (hx : 0 ≤ X) : 0 ≤ R * X * R := by
  have ht := star_left_conjugate_le_conjugate hx R
  rwa [hR.isSelfAdjoint.star_eq,mul_zero,zero_mul] at ht

theorem sandwich_le (hR : IsStarProjection R) (hx : X ≤ 1) : R * X * R ≤ R := by
  have ht := star_left_conjugate_le_conjugate hx R
  rwa [hR.isSelfAdjoint.star_eq,mul_one,hR.isIdempotentElem.eq] at ht

theorem contract_square (hx : 0 ≤ X) (hx1 : X ≤ 1) : X*X ≤ X := by
  have ht := star_left_conjugate_le_conjugate hx1 (CFC.sqrt X)
  rw [(CFC.sqrt_nonneg X).isSelfAdjoint.star_eq,mul_one,
    CFC.sqrt_mul_sqrt_self X hx] at ht
  have he : CFC.sqrt X * X * CFC.sqrt X = X*X := by
    conv_lhs => lhs; rhs; rw [← CFC.sqrt_mul_sqrt_self X hx]
    rw [← mul_assoc,CFC.sqrt_mul_sqrt_self X hx,mul_assoc,CFC.sqrt_mul_sqrt_self X hx]
  exact he.symm.le.trans ht

theorem sandwich_square (hR : IsStarProjection R) (hx : 0 ≤ X) (hx1 : X ≤ 1) :
    (normalizedTrace (X*X)).re - 2*(normalizedTrace ((1-R)*X)).re ≤
      (normalizedTrace (X*(R*X*R))).re := by
  have ht := normalizedTrace_mul_re_mono hR.one_sub.nonneg (contract_square hx hx1)
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re] at ht
  have hv := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg X _ hx
    (sandwich_pos hR.one_sub hx))).1
  have hc : normalizedTrace (X*(X*R)) = normalizedTrace (R*(X*X)) := by
    rw [←mul_assoc, normalizedTrace_mul_comm]
  have hd : normalizedTrace (X*(R*X)) = normalizedTrace (R*(X*X)) := by
    rw [normalizedTrace_mul_comm X, mul_assoc]
  simp only [sub_mul,one_mul,mul_sub,mul_one] at hv
  simp only [normalizedTrace_sub, Complex.sub_re, hc, hd] at hv
  linarith only [ht,hv]

namespace First

variable (b : First a c)

noncomputable abbrev inside (i : Fin n) (p : CMatrix d) :=
  b.R i * c.symm p * b.R i

noncomputable abbrev trial (i : Fin n) (p : CMatrix d) := c.symm (b.inside i p)

theorem inside_pos (i : Fin n) (hp : 0 ≤ p) : 0 ≤ b.inside i p :=
  sandwich_pos (b.proj i) (c.symm_pos hp)

theorem trial_pos (i : Fin n) (hp : 0 ≤ p) : 0 ≤ b.trial i p :=
  c.symm_pos (b.inside_pos i hp)

theorem trial_le (i : Fin n) (hp : p ≤ 1) : b.trial i p ≤ 1 :=
  c.symm_le_one ((sandwich_le (b.proj i) (c.symm_le_one hp)).trans (b.proj i).le_one)

theorem inside_trace (i : Fin n) (p : CMatrix d) :
    normalizedTrace (b.inside i p) = normalizedTrace (b.R i * c.symm p) := by
  rw [inside, normalizedTrace_mul_comm _ (b.R i),←mul_assoc,(b.proj i).isIdempotentElem.eq]

theorem trial_trace (i : Fin n) (hp : 0 ≤ p) :
    (normalizedTrace (b.trial i p)).re ≤ (normalizedTrace p).re := by
  have ht := normalizedTrace_mul_re_mono (c.symm_pos hp) (b.proj i).le_one
  rw [normalizedTrace_mul_comm _ (b.R i),mul_one,c.symm_trace] at ht
  rwa [trial,c.symm_trace,b.inside_trace]

theorem trial_leak (i : Fin n) (hp : 0 ≤ p) :
    (normalizedTrace ((1 - a.S i) * b.trial i p)).re ≤ 2*width * (normalizedTrace p).re := by
  have ht := normalizedTrace_mul_re_mono (b.inside_pos i hp) (b.high i)
  have he : b.inside i p * b.R i = b.inside i p := by
    rw [inside,mul_assoc (_ * _),(b.proj i).isIdempotentElem.eq]
  rw [mul_smul_comm,he,normalizedTrace_real_smul] at ht
  have hh := b.trial_trace i hp
  rw [trial,c.symm_trace] at hh
  rw [trial,c.symm_flip,map_sub,c.symm_one,mul_sub,mul_one,normalizedTrace_sub,Complex.sub_re]
  linarith only [ht,mul_le_mul_of_nonneg_left hh width_pos.le]

end First

theorem Second.trial_overlap (e : Second b) (i : Fin n)
    (hp : IsStarProjection p) (hle : p ≤ e.Q i) :
    (normalizedTrace p).re - 2*c.variance p - 4*margin*(normalizedTrace p).re ≤
      (normalizedTrace (p * b.trial i p)).re := by
  have ht := normalizedTrace_mul_re_mono hp.nonneg (e.high i)
  rw [mul_smul_comm,(IsStarProjection.le_iff_mul_eq_left hp (e.proj i)).mp hle,normalizedTrace_real_smul,
    c.symm_flip] at ht
  have hh := sandwich_square (b.proj i) (c.symm_pos hp.nonneg) (c.symm_le_one hp.le_one)
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,c.symm_trace] at hh
  have hs := sq_nonneg (hsNorm (p - c.symm p))
  rw [hsNorm_sub_sq_selfAdjoint hp.isSelfAdjoint (c.symm_pos hp.nonneg).isSelfAdjoint,
    hp.isIdempotentElem.eq] at hs
  rw [Channel.variance,hp.isIdempotentElem.eq, First.trial,
    c.symm_flip p (b.inside i p), normalizedTrace_mul_comm (b.inside i p), First.inside]
  linarith only [ht,hh,hs]

end MIPStar.Connes.FineCut
