import Connes.GapFormal.PricePositive

/-! Dinur/paper/costweighted.tex eq:bothprice. The pointwise real
four-coordinate estimate used after the common insertion. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel.Fee
open Leakage Hash
set_option maxHeartbeats 1800000

variable (t i j a b : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε))
include h

/-- Express the scalar test with its positive denominators cleared (eq:bothprice). -/
lemma denominator_identity :
    den t*(shift t)^2*test t i j a b =
      fixed t i j + den t*(shift t)^2*rateZ*cap t*j^2 +
      den t*hform (shift t*a) (shift t*b) (u₁ t i j) (u₂ t i j) := by
  have h₁ := shift_pos t h.1
  have h₂ := den_pos' h
  rw [lifted]
  simp only [eigenX,margin,hform,fixed,u₁,u₂,show weight t = 1 / shift t by rfl,
    show frac t = polyP t / den t by rfl]
  field_simp
  ring

/-- The four-coordinate spectral test is nonnegative (eq:bothprice). -/
theorem test_nn : 0 ≤ test t i j a b := by
  have e := tested t i j h
  have d := den_pos' h
  have y := shift_pos t h.1
  have z := hh_ok.2.2
  apply nonneg_of_mul_nonneg_right _ (mul_pos d (pow_pos y 2))
  rw [denominator_identity t i j a b h]
  apply nonneg_of_mul_nonneg_right _ z
  have f := mul_le_mul_of_nonneg_left
    (schur (shift t*a) (shift t*b) (u₁ t i j) (u₂ t i j)) d.le
  unfold cleared extra at e
  linarith only [e,f]

#print axioms denominator_identity
#print axioms test_nn
end MIPStar.GapFormal.ScalePrice.Channel.Fee
