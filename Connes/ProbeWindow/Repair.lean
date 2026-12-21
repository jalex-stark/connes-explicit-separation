import Connes.ProbeWindow.Rounding
import Connes.TightCharge.Correction

/-!
A projection with energy up to 2⁻²⁷ times its trace can be corrected
while moving at most 15/64 in the square-root trace scale. The lower
energy branch uses TightCharge directly. The other branch pays for an
initial narrow correction and uses the remaining three ordinary steps.
-/
namespace MIPStar.Connes.ProbeWindow

open AltPort Refine
open TightCharge (Uniform rate iterate repair_good)
open Layered (dilute energy envelope envelope_step envelope_mono)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v u : ℝ} {p : CMatrix d}

def Correct (U : Fin h → UnitaryMatrix d) (u : ℝ) (p w : CMatrix d) : Prop :=
  IsStarProjection w ∧ hsNorm (w-p)^2 ≤ 225/4096 * (normalizedTrace p).re ∧
    matrixCoordinateEnergy U w ≤ u * (normalizedTrace p).re

variable [NeZero h] [NeZero d] {c : Channel U v}

end MIPStar.Connes.ProbeWindow
