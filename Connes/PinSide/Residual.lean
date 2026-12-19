import Connes.PinSide.Weights

/-! The auxiliary joint event B(1−C) fits inside the complement of AC. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem disjoint (ha : Effect A) (hb : Effect B) (hc : Effect C)
    (ac : Commute A C) (bc : Commute B C) (x : H) :
    dprod x ((B*(1-C)) x) ≤ dprod x ((1-A*C) x) := by
  have h : (1-A*C) - B*(1-C) = (1-A)*C + (1-B)*(1-C) := by
    simp only [sub_mul,one_mul]
    abel
  apply sub_nonneg.mp
  rw [← dot_sub, ← ContinuousLinearMap.sub_apply,h,ContinuousLinearMap.add_apply,dot_add']
  exact add_nonneg
    ((ha.neg.mul hc (compatible' ac)).1.re_inner_nonneg_right x)
    ((hb.neg.mul hc.neg (compatible' (compatible bc))).1.re_inner_nonneg_right x)

theorem auxiliary (ha : Effect A) (hb : Effect B) (hc : Effect C)
    (ac : Commute A C) (bc : Commute B C) (z ψ : H) :
    2 * dprod (B z) ((1-C) ψ) ≤ ‖z - A (C ψ)‖^2 / 5 + 6 * pair B (1-C) ψ +
      (pair A C ψ - ‖A (C ψ)‖^2) := by
  have h := hb.mul hc.neg (compatible bc)
  have h1 := five h (z-(A*C) ψ) ψ
  have h2 := cauchy h ((A*C) ψ) ψ
  have h3 := (disjoint ha hb hc ac bc ((A*C) ψ)).trans (reserve (ha.mul hc ac) ψ)
  rw [dot_sub'] at h1
  rw [hb.flip,pair,pair,hb.flip ψ,ha.flip ψ]
  simp only [ContinuousLinearMap.mul_apply] at h1 h2 h3
  linarith only [h1,h2,h3]

#print axioms disjoint
#print axioms auxiliary
end MIPStar.Connes.PinSide
