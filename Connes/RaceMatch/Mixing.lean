module

public import Connes.LiftCut.Regular

@[expose] public section
/-!
# Two different diagonal mixing tolerances

The short power only needs 1/64 mixing in order to test a rectangular
eigenmatrix by its singular-value clamp. The long power automatically
has much smaller error. Use sixteen subintervals to achieve the required decay at ng ≥ 5.
-/
namespace MIPStar.Connes.RaceMatch

open Matrix ThomGame.Analysis Crown Terminal Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

structure Works (w : Window) (g : ℝ) : Prop where
  gap : 5/512*w.gap ≤ g
  upper : g ≤ 1
  long : 21 ≤ w.gapBits
  wide : w.rhoBits ≤ 128

theorem initial (hw : Works w g) : (1-g)^w.steps ≤ 1/64 := by
  let m := 2^(w.gapBits+5)
  have h : 0 ≤ g := (mul_nonneg (by norm_num) w.gap_pos.le).trans hw.gap
  have eq : (m:ℝ)*(5/512*w.gap) = 5/16 := by
    unfold m
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,Window.gap,tiny]
    rw [show (1/2:ℝ)^w.gapBits = ((2:ℝ)^w.gapBits)⁻¹ by rw [one_div,inv_pow]]
    field_simp
    ring
  have he : 21/16 ≤ (1+g)^m := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ g) m)
    linarith only [eq,mul_le_mul_of_nonneg_left hw.gap (Nat.cast_nonneg (α:=ℝ) m)]
  have hl : 0 ≤ 1-g := sub_nonneg.mpr hw.upper
  have hc : 0 ≤ (1+g)*(1-g) := mul_nonneg (by positivity) hl
  have hu : (1+g)*(1-g) ≤ 1 := by linarith only [sq_nonneg g]
  have hp := pow_le_one₀ hc hu (n:=m)
  rw [mul_pow] at hp
  have ht : (1-g)^m ≤ 16/21 := by
    linarith only [hp,mul_le_mul_of_nonneg_right he (pow_nonneg hl m)]
  have hn : w.steps = m*16 := by
    rw [Window.steps,show w.gapBits+9 = w.gapBits+5+4 by omega,pow_add]
    rfl
  rw [hn,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hl _) ht _).trans (by norm_num)

theorem final_power (hw : Works w g) : (1-g)^w.total ≤ w.rho^4 := by
  rw [Window.total,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hw.upper) w.steps) (initial hw) _).trans ?_
  have ht : (1/2:ℝ)^128 ≤ w.rho :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.wide
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 4)

variable [NeZero m] [NeZero h]

theorem short (hw : Works w g) (P : MatrixScalarGapPartition W g) (hne : ∀ i, P.E i ≠ 0) :
    matrixScalarMixingError P.E (heat W w.steps) ≤ 1/64 :=
  (P.scalarCornerError_le hw.upper hne w.steps).trans (initial hw)

theorem long (hw : Works w g) (P : MatrixScalarGapPartition W g) (hne : ∀ i, P.E i ≠ 0) :
    matrixScalarMixingError P.E (heat W w.total) ≤ w.rho^4 :=
  (P.scalarCornerError_le hw.upper hne w.total).trans (final_power hw)

end
end MIPStar.Connes.RaceMatch
