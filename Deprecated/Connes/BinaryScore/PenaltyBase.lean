import Deprecated.Connes.BinaryScore.GeometryBase
import Deprecated.Connes.BinaryScore.ScoreBase

/-! Commuting-operator upper bound for the event checks. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contraction (T : H →L[ℂ] H) (h : T.IsPositive) (k : (1-T).IsPositive) (v : H) :
    ‖T v‖^2 ≤ dprod v (T v) := by
  have c : Commute T (1-T) := by
    change T*(1-T) = (1-T)*T
    simp [mul_sub,sub_mul]
  have p : (T*(1-T)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive] at h k ⊢
    exact Commute.mul_nonneg h k c
  have u := p.re_inner_nonneg_right v
  change 0 ≤ (inner ℂ v (T (v - T v))).re at u
  have i : inner ℂ (T v) (T v) = inner ℂ v (T (T v)) := h.isSymmetric v (T v)
  rw [map_sub, inner_sub_right, ← i, Complex.sub_re] at u
  rw [← dprod_self]
  exact sub_nonneg.mp u

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (S : CoStrategy (X × A) (Y ⊕ X × A) Bool B H) (e : Bool ≃ B)

end MIPStar.Connes.BinaryScore
