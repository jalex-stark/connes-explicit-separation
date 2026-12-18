module

public import Connes.Charge.Cap
public import Connes.FineCut.Trial

/-!
# Compression away from a large defect

For a positive X this compression costs at most twice the trace of
the removed projection against X², with no bound on the norm of X.
-/

@[expose] public section
namespace MIPStar.Connes.Charge

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m : ℕ} {A R X P : CMatrix m}

theorem hs_sq (hx : 0 ≤ X) : hsNorm X ^ 2 = (normalizedTrace (X * X)).re := by
  have he := congrArg Complex.re (normalizedTrace_gram X)
  rw [hx.isSelfAdjoint.star_eq,Complex.ofReal_re] at he
  exact he.symm

theorem pairing (hr : IsStarProjection R) (X : CMatrix m) :
    normalizedTrace (R*X*R*(R*X*R)) = normalizedTrace (X*(R*X*R)) := by
  rw [←mul_assoc,←mul_assoc,mul_assoc (R*X) R R,hr.isIdempotentElem.eq,
    normalizedTrace_mul_comm _ R]
  simp only [←mul_assoc,hr.isIdempotentElem.eq]
  rw [normalizedTrace_mul_comm (R*X*R) X]
  simp only [←mul_assoc]

theorem split (hr : IsStarProjection R) (hx : 0 ≤ X) :
    hsNorm X ^ 2 = hsNorm (R*X*R)^2 + hsNorm (X-R*X*R)^2 := by
  have hy := FineCut.sandwich_pos hr hx
  rw [hsNorm_sub_sq_selfAdjoint hx.isSelfAdjoint hy.isSelfAdjoint,hs_sq hx,hs_sq hy,pairing hr]
  ring

theorem distance (hr : IsStarProjection R) (hx : 0 ≤ X) :
    hsNorm (X-R*X*R)^2 ≤ 2*(normalizedTrace ((1-R)*(X*X))).re := by
  have hv := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg X _ hx
    (FineCut.sandwich_pos hr.one_sub hx))).1
  have hc : normalizedTrace (X*(X*R)) = normalizedTrace (R*(X*X)) := by
    rw [←mul_assoc,normalizedTrace_mul_comm]
  have hd : normalizedTrace (X*(R*X)) = normalizedTrace (R*(X*X)) := by
    rw [normalizedTrace_mul_comm X,mul_assoc]
  simp only [sub_mul,one_mul,mul_sub,mul_one,normalizedTrace_sub,Complex.sub_re,hc,hd] at hv
  rw [hsNorm_sub_sq_selfAdjoint hx.isSelfAdjoint (FineCut.sandwich_pos hr hx).isSelfAdjoint,
    pairing hr,sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re]
  linarith only [hv]

theorem square_pos (hx : 0 ≤ X) : 0 ≤ X * X := by
  simpa only [hx.isSelfAdjoint.star_eq] using star_mul_self_nonneg X

theorem cap_pair (ha : 0 ≤ A) (hx : 0 ≤ X) :
    (normalizedTrace (A * ((1-high A)*X*(1-high A)*((1-high A)*X*(1-high A))))).re ≤
      (normalizedTrace (cap A * (X*X))).re := by
  let R := 1-high A
  have hr := (high_proj ha).one_sub
  have he : normalizedTrace (A * (R*X*R*(R*X*R))) =
      normalizedTrace ((R*A*R) * (X*R*X)) := by
    rw [←mul_assoc (R*X*R) (R*X),←mul_assoc A,normalizedTrace_mul_comm _ R]
    simp only [←mul_assoc]
    rw [mul_assoc _ R R,hr.isIdempotentElem.eq]
  have ht := star_left_conjugate_le_conjugate hr.le_one X
  rw [hx.isSelfAdjoint.star_eq,mul_one] at ht
  have hh := normalizedTrace_mul_re_mono (FineCut.sandwich_pos hr ha) ht
  have hu := normalizedTrace_mul_re_mono (square_pos hx) (small_cap ha)
  rw [normalizedTrace_mul_comm (X*X),normalizedTrace_mul_comm (X*X)] at hu
  rw [he]
  exact hh.trans hu

theorem controlled (ha : 0 ≤ A) (hx : 0 ≤ X) :
    hsNorm (X-(1-high A)*X*(1-high A))^2 ≤ 2*(normalizedTrace (cap A * (X*X))).re := by
  have hh := distance (high_proj ha).one_sub hx
  rw [sub_sub_cancel] at hh
  have hu := normalizedTrace_mul_re_mono (square_pos hx) (high_cap ha)
  rw [normalizedTrace_mul_comm (X*X),normalizedTrace_mul_comm (X*X)] at hu
  exact hh.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

end MIPStar.Connes.Charge
