module

public import Connes.ProbeWindow.Rounding
public import Connes.TightCharge.Correction

@[expose] public section
/-!
A projection with energy up to 2⁻²⁷ times its trace can be corrected
while moving at most 15/64 in the square-root trace scale. The lower
energy branch uses TightCharge directly. The other branch pays for an
initial narrow correction and uses the remaining three ordinary steps.
-/
namespace MIPStar.Connes.ProbeWindow

open ThomGame.Analysis Refine
open TightCharge (Uniform rate iterate repair_good)
open Layered (dilute energy envelope envelope_step envelope_mono)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v u : ℝ} {p : CMatrix d}

def Correct (U : Fin h → UnitaryMatrix d) (u : ℝ) (p w : CMatrix d) : Prop :=
  IsStarProjection w ∧ hsNorm (w-p)^2 ≤ 225/4096 * (normalizedTrace p).re ∧
    matrixCoordinateEnergy U w ≤ u * (normalizedTrace p).re

theorem after_first {e x t : ℝ} (ht : 0 ≤ t) (hl : 2^40*t ≤ e)
    (hr : e ≤ 2^59*t) (h : x^2 ≤ e*t) :
    x ≤ rate 1 * t ∧ x ≤ (1/2)^20 * e := by
  have he := (by positivity : 0 ≤ 2^40*t).trans hl
  rw [rate]
  constructor
  · refine (Real.le_sqrt_of_sq_le h).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    linarith only [mul_le_mul_of_nonneg_right hr ht,sq_nonneg t]
  · refine (Real.le_sqrt_of_sq_le h).trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    linarith only [mul_le_mul_of_nonneg_left hl he]

theorem add_move {a b r t e x : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r ≤ a+b)
    (ha : a^2 ≤ (6*1024)^2 * x) (hb : b^2 ≤ 25/4*2^20 * e)
    (hx : x ≤ (1/2)^20*e) (he : e ≤ (1/2)^27*t) :
    r^2 ≤ 225/4096 * t := by
  linarith only [pow_le_pow_left₀ hr h 2,ha,hb,hx,he,ht,sq_nonneg (20*a-b)]

variable [NeZero h] [NeZero d] {c : Channel U v}

end MIPStar.Connes.ProbeWindow
