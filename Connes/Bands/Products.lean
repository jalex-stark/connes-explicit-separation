module

public import Connes.Bands.Links

@[expose] public section
/-! Each compressed matrix entry has almost the full source mass.
All errors in the estimate are local to the two vertices. -/
namespace MIPStar.Connes.Bands

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem gram (X : CMatrix m) : mass (star X*X) = hsNorm X^2 := by
  rw [mass,normalizedTrace_gram,Complex.ofReal_re]

theorem subtract (X Y : CMatrix m) : mass (X-Y) = mass X - mass Y := by
  rw [mass,mass,mass,normalizedTrace_sub,Complex.sub_re]

theorem overlap {P Q E : CMatrix m}
    (hp : IsStarProjection P) (hq : IsStarProjection Q) (he : IsStarProjection E)
    (hl : P ≤ E) (hr : Q ≤ E) : mass P + mass Q - mass E ≤ mass (P*Q) := by
  have h : 0 ≤ mass ((E-P)*(E-Q)) :=
    (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _
      (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))).1
  rw [sub_mul,mul_sub,mul_sub,he.isIdempotentElem.eq,
    (IsStarProjection.le_iff_mul_eq_right hq he).mp hr,
    (IsStarProjection.le_iff_mul_eq_left hp he).mp hl,subtract,subtract,subtract] at h
  linarith only [h]

theorem gram_product (X Y : CMatrix m) :
    hsNorm (X*star Y)^2 = mass ((star X*X)*(star Y*Y)) := by
  rw [←gram,StarMul.star_mul,star_star,mul_assoc Y,exchange Y]
  simp only [mul_assoc]

namespace Data.Anchor

end Data.Anchor
end
end MIPStar.Connes.Bands
