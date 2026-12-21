import Connes.PinScore.Distance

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

#print axioms cut_event
end MIPStar.Connes.PinScore
