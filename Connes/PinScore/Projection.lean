import Connes.PinScore.Cross

/-! Sequential measurements recover the two active branches. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem cut_event (hu : Effect U) (hp : Effect P) (hq : Effect Q)
    (uid : U * U = U) (qid : Q * Q = Q) (uq : Commute U Q) (pq : Commute P Q) (ψ : H) :
    pair (P * U * P) Q ψ = ‖U (P (Q ψ))‖^2 := by
  have h1 : U (U (P ψ)) = U (P ψ) := DFunLike.congr_fun uid _
  have h2 : Q (Q (U (P ψ))) = Q (U (P ψ)) := DFunLike.congr_fun qid _
  change dprod (P (U (P ψ))) (Q ψ) = _
  rw [hp.flip,← dprod_self, switch pq, switch uq, hq.flip,h2,← switch uq,← hu.flip,h1]

theorem compl_id (uid : U * U = U) : (1-U) * (1-U) = 1-U := by
  rw [mul_sub,mul_one,sub_mul,uid,one_mul,sub_self,sub_zero]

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

#print axioms cut_event
#print axioms active
#print axioms other
end MIPStar.Connes.PinScore
