import Connes.PinScore.Projection
import Deprecated.Connes.PinScore.Cross

/-! Declarations formerly in `Connes.PinScore.Projection` that no main theorem uses. -/

/-! Sequential measurements recover the two active branches. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem active (hu : Effect U) (hp : Effect P) (hr : Effect R) (hq : Effect Q)
    (ur : Commute U R) (uq : Commute U Q) (pq : Commute P Q) (ψ : H) :
    ‖U (P ((1-Q) ψ))‖^2 ≤ 2 * pair U (1-Q) ψ +
      4 * pair U (1-R) ψ + 4 * mismatch P R ψ := by
  have h : U (P ((1-Q) ψ)) = U ((1-Q) ψ) - (1-Q) (U ((1-P) ψ)) := by
    rw [← switch (compatible uq),← switch (compatible' (compatible pq)),← map_sub]
    simp
  rw [h]
  have hl := joint hu hq.neg (compatible uq) ψ
  have hk := (hq.neg.shrink _).trans (transfer hu hp hr ur ψ)
  exact (diff_bound _ _).trans (by linarith only [hl,hk])

theorem other (hu : Effect U) (uid : U * U = U) (x y : H) :
    ‖(1-U) y‖^2 ≤ ‖U x - y‖^2 := by
  have h := hu.neg.shrink (y-U x)
  have hid : U (U x) = U x := DFunLike.congr_fun uid _
  rw [map_sub,ContinuousLinearMap.sub_apply (1 : H →L[ℂ] H) U (U x),
    ContinuousLinearMap.one_apply,hid,sub_self,sub_zero,norm_sub_rev] at h
  exact h

#print axioms active
#print axioms other
end MIPStar.Connes.PinScore
