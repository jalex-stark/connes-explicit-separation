import Deprecated.Connes.PinScore.Weighted
import Deprecated.Connes.PinScore.Cross

/-! Calibration for commuting effects. The proof needs no dilation or projectivity. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

noncomputable def raw (U P V R Q : H →L[ℂ] H) (ψ : H) :=
  pair P Q ψ + (1-dprod (U ψ) ψ) +
  3 * pair (1-P) V ψ + 6 * pair U (1-R) ψ + 7 * pair U (1-Q) ψ +
  7 * mismatch P R ψ + 4 * mismatch U V ψ

theorem expand (P Q : H →L[ℂ] H) (ψ w : H) :
    dprod w (P (Q ψ)) = dprod w ψ - dprod w ((1-P) ψ) -
      dprod w ((1-Q) ψ) + dprod w ((1-P) ((1-Q) ψ)) := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub,dot_sub]
  ring

theorem core (hu : Effect U) (hv : Effect V) (hp : Effect P)
    (hr : Effect R) (hq : Effect Q) (uv : Commute U V)
    (ur : Commute U R) (uq : Commute U Q) (pv : Commute P V)
    (pq : Commute P Q) (ψ : H) :
    ‖U (V ψ) - P (Q ψ)‖^2 + 2 * pair U (1-Q) ψ +
      4 * pair U (1-R) ψ + 5 * mismatch P R ψ + 1 ≤ raw U P V R Q ψ := by
  have hl := one_side hu hv hp.neg uv (compatible' pv) ψ
  have hr' := one_side hv hu hq.neg uv.symm (compatible' uq.symm) ψ
  rw [switch uv.symm, pair_swap (1-Q),pair_swap (1-V)] at hr'
  have hm := cross hu hp hq hr hv uq ur pq ψ
  have hm' : dprod (U (V ψ)) ψ = pair U V ψ := by rw [hu.flip]; exact dprod_swap _ _
  have h0 := (sq_nonneg _).trans (joint hu.neg hv (compatible' uv) ψ)
  rw [norm_diff, expand P Q, hm']
  unfold raw
  unfold mismatch at hm ⊢
  linarith only [hl,hr',hm,h0,joint hu hv uv ψ,joint hp hq pq ψ,total U V ψ]

#print axioms core
end MIPStar.Connes.PinScore
