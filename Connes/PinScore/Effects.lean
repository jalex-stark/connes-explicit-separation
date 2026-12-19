import Connes.EventScore.Marginal

/-! Effects and real two-point probabilities. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

def Effect (U : H →L[ℂ] H) : Prop := U.IsPositive ∧ (1-U).IsPositive

noncomputable def pair (U V : H →L[ℂ] H) (ψ : H) := dprod (U ψ) (V ψ)

noncomputable def mismatch (U V : H →L[ℂ] H) (ψ : H) :=
  pair U (1-V) ψ + pair (1-U) V ψ

theorem Effect.neg (hu : Effect U) : Effect (1-U) :=
  ⟨hu.2, by simpa using hu.1⟩

theorem Effect.flip (hu : Effect U) (u v : H) : dprod (U u) v = dprod u (U v) :=
  congrArg Complex.re (hu.1.isSymmetric u v)

theorem Effect.bound (hu : Effect U) (ψ : H) : ‖U ψ‖^2 ≤ dprod ψ (U ψ) :=
  contraction U hu.1 hu.2 ψ

theorem Effect.shrink (hu : Effect U) (ψ : H) : ‖U ψ‖^2 ≤ ‖ψ‖^2 := by
  apply (hu.bound ψ).trans
  rw [← dprod_self]
  have h : 0 ≤ dprod ψ ((1-U) ψ) := hu.2.re_inner_nonneg_right _
  simpa [dprod,inner_sub_right,sub_nonneg] using h

theorem Effect.mul (hu : Effect U) (hv : Effect V) (uv : Commute U V) :
    Effect (U * V) := by
  have h : 0 ≤ U := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hu.1
  have k : 0 ≤ V := (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hv.1
  constructor
  · exact (ContinuousLinearMap.nonneg_iff_isPositive _).mp (Commute.mul_nonneg h k uv)
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, show 1-U*V=(1-U)+U*(1-V) by
    rw [mul_sub,mul_one]; abel]
  exact add_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hu.2)
    (Commute.mul_nonneg h ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr hv.2)
      ((Commute.one_right _).sub_right uv))

theorem switch (uv : Commute U V) (ψ : H) : U (V ψ) = V (U ψ) :=
  DFunLike.congr_fun uv.eq ψ

theorem joint (hu : Effect U) (hv : Effect V) (uv : Commute U V) (ψ : H) :
    ‖U (V ψ)‖^2 ≤ pair U V ψ := by
  unfold pair
  rw [hu.flip]
  exact (hu.mul hv uv).bound ψ

theorem pair_swap (U V : H →L[ℂ] H) (ψ : H) : pair U V ψ = pair V U ψ :=
  dprod_swap _ _

theorem compatible (uv : Commute U V) : Commute U (1-V) :=
  (Commute.one_right _).sub_right uv

theorem compatible' (uv : Commute U V) : Commute (1-U) V :=
  (compatible uv.symm).symm

theorem total (U V : H →L[ℂ] H) (ψ : H) :
    pair U V ψ + pair U (1-V) ψ = dprod (U ψ) ψ := by
  simp [pair,dprod]

theorem mismatch_swap (U V : H →L[ℂ] H) (ψ : H) :
    mismatch U V ψ = mismatch V U ψ := by
  unfold mismatch
  rw [pair_swap U,pair_swap (1-U),add_comm]

#print axioms Effect.shrink
#print axioms Effect.mul
#print axioms joint
#print axioms total
end MIPStar.Connes.PinScore
