import Connes.PinSide.Triangle

/-! Dual directional charges and their joint lower bound. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

noncomputable def tariff (A B R C T : H →L[ℂ] H) (ψ : H) :=
  pair A C ψ + pair B R ψ + 2 * (1 - dprod (T ψ) ψ) +
  8 * pair (1-A) T ψ + 8 * pair (1-B) T ψ +
  12 * mismatch A R ψ + 8 * mismatch B C ψ

theorem dual (ha : Effect A) (hb : Effect B) (hr : Effect R) (hc : Effect C)
    (ht : Effect T) (ar : Commute A R) (br : Commute B R)
    (ac : Commute A C) (bc : Commute B C) (at' : Commute A T)
    (bt : Commute B T) (ψ : H) :
    4/5 * (‖T ψ - A (C ψ)‖^2 + ‖T ψ - B (R ψ)‖^2) + 4 * mismatch A R ψ + 2 ≤
      tariff A B R C T ψ := by
  unfold tariff
  linarith only [calibration ha hb hc ht ac bc at' bt ψ,
    calibration hb ha hr ht br ar bt at' ψ]

theorem floor (ha : Effect A) (hb : Effect B) (hr : Effect R) (hc : Effect C)
    (ht : Effect T) (ar : Commute A R) (br : Commute B R)
    (ac : Commute A C) (bc : Commute B C) (at' : Commute A T)
    (bt : Commute B T) (ψ : H) : 2 ≤ tariff A B R C T ψ := by
  have d := dual ha hb hr hc ht ar br ac bc at' bt ψ
  have k := (sq_nonneg _).trans (consistency ha hr ψ)
  exact (le_add_of_nonneg_left (by positivity)).trans d

theorem recover {D : H →L[ℂ] H} (ha : Effect A) (hb : Effect B)
    (hr : Effect R) (hc : Effect C) (ht : Effect T) (hd : Effect D)
    (ar : Commute A R) (br : Commute B R) (ac : Commute A C)
    (bc : Commute B C) (at' : Commute A T) (bt : Commute B T)
    (dc : Commute D C) (did : D * D = D) (cid : C * C = C) (ψ : H)
    (h : ‖T ψ-D (R ψ)‖^2 ≤ ‖T ψ-B (R ψ)‖^2) :
    mismatch A R ψ + (pair (A*D*A) (1-C) ψ + pair (A*(1-D)*A) C ψ) ≤
      25/9 * (tariff A B R C T ψ - 2) := by
  rw [together ha hd hc did cid ac dc]
  linarith only [h,dual ha hb hr hc ht ar br ac bc at' bt ψ,by_tag ha hd hr C T ψ,
    (sq_nonneg _).trans (consistency ha hr ψ)]

#print axioms dual
#print axioms floor
#print axioms recover
end MIPStar.Connes.PinSide
