import Deprecated.Connes.PinScore.Distance
import Deprecated.Connes.BinaryScore.Penalty
import Deprecated.Connes.EventScore.Setup

/-! Successive effects are controlled by joint effects and consistency. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem transfer (hu : Effect U) (hp : Effect P) (hr : Effect R)
    (ur : Commute U R) (ψ : H) :
    ‖U ((1-P) ψ)‖^2 ≤ 2*pair U (1-R) ψ + 2*mismatch P R ψ := by
  have eq : U ((1-P) ψ) = U ((1-R) ψ) - U (P ψ - R ψ) := by
    rw [← map_sub]
    congr 1
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
    abel
  rw [eq]
  exact (diff_bound _ _).trans (add_le_add
    (by gcongr; exact joint hu hr.neg (compatible ur) ψ)
    (by gcongr; exact (hu.shrink _).trans (consistency hp hr ψ)))

theorem cross_eq (hu : Effect U) (hq : Effect Q)
    (uq : Commute U Q) (pq : Commute P Q) (ψ : H) :
    dprod (U (V ψ)) (P (Q ψ)) = dprod (Q (V ψ)) (U (P ψ)) := by
  -- P and Q belong to opposite players.
  rw [hu.flip, hq.flip, switch pq, switch uq]

theorem cross (hu : Effect U) (hp : Effect P) (hq : Effect Q) (hr : Effect R) (hv : Effect V)
    (uq : Commute U Q) (ur : Commute U R) (pq : Commute P Q) (ψ : H) :
    -2 * dprod (U (V ψ)) ((1-P) ((1-Q) ψ)) ≤
    2 * pair U (1-Q) ψ + 2 * mismatch U V ψ +
      (2 * pair U (1-R) ψ + 2 * mismatch P R ψ) := by
  rw [cross_eq hu hq.neg (compatible uq) (compatible' (compatible pq))]
  refine (dot_le _ _).trans (add_le_add ?_ (transfer hu hp hr ur ψ))
  have k := transfer hq.neg hv.neg hu.neg (compatible (compatible' uq.symm)) ψ
  rw [sub_sub_cancel,sub_sub_cancel,mismatch,sub_sub_cancel,sub_sub_cancel,pair_swap (1-Q) U,
    pair_swap (1-V) U,pair_swap V (1-U)] at k
  exact k

end MIPStar.Connes.PinScore
