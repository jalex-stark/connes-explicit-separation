import Deprecated.Connes.PinScore.Projection
import Deprecated.Connes.PinScore.Core

/-! A recovered ternary measurement charges no more than the excess binary losses. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem calibrated (hu : Effect U) (hv : Effect V) (hp : Effect P)
    (hr : Effect R) (hq : Effect Q) (uv : Commute U V)
    (ur : Commute U R) (uq : Commute U Q) (pv : Commute P V)
    (pq : Commute P Q) (ψ : H) :
    1 ≤ raw U P V R Q ψ := by
  have a := (sq_nonneg _).trans (joint hu hq.neg (compatible uq) ψ)
  have b := (sq_nonneg _).trans (joint hu hr.neg (compatible ur) ψ)
  have c := (sq_nonneg _).trans (consistency hp hr ψ)
  have k := core hu hv hp hr hq uv ur uq pv pq ψ
  exact le_trans (le_add_of_nonneg_left (by positivity)) k

theorem recovery (hu : Effect U) (hv : Effect V) (hp : Effect P)
    (hr : Effect R) (hq : Effect Q) (uv : Commute U V)
    (ur : Commute U R) (uq : Commute U Q) (pv : Commute P V)
    (pq : Commute P Q) (uid : U * U = U) (qid : Q * Q = Q) (ψ : H) :
    mismatch P R ψ + (pair (P * U * P) (1-Q) ψ + pair (P * (1-U) * P) Q ψ) + 1 ≤
      raw U P V R Q ψ := by
  rw [cut_event hu hp hq.neg uid (compl_id qid) (compatible uq) (compatible pq),
    cut_event hu.neg hp hq (compl_id uid) qid (compatible' uq) pq]
  linarith only [core hu hv hp hr hq uv ur uq pv pq ψ, active hu hp hr hq ur uq pq ψ,
    other hu uid (V ψ) (P (Q ψ))]

#print axioms calibrated
#print axioms recovery
end MIPStar.Connes.PinScore
