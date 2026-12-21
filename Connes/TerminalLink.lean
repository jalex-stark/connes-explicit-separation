import Connes.TerminalWindow
import Connes.Refine.Recover
import Connes.GyzInterface
import Connes.Stack.Column
import Connes.Remedy.Weak
import Connes.Stack.Edit

/-! TERMINAL §7. Keep the original coefficient when returning from
the corrected tuple to the unedited compression. -/
namespace MIPStar.Connes.Terminal

open AltPort Crown
open Refine (unit_bound)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

structure Link (p : Profile) (w : Window) (b o : ℝ) : Prop where
  cap : p.factor ≤ 1024
  output : o^2 + 4*b ≤ 2*w.root^2
  distance : 2*(w.buffer + w.total*w.root + w.mixed) ≤ p.error
  energy : 6*(2*(w.mixed/w.total) + 2*w.mixed^2) ≤ p.error^2

variable {m h : ℕ} {p : Profile} {w : Window} {b o : ℝ}
    {v : Fin h → UnitaryMatrix m} {D : StarSubalgebra ℂ (CMatrix m)}

def Normal (p : Profile) (w : Window) (o : ℝ) (v : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ p.factor * Real.sqrt (matrixCoordinateEnergy v X) + w.buffer ∧
    Real.sqrt (matrixCoordinateEnergy v Y) ≤ o

variable (hw : w.Valid) (l : Link p w b o)
    (S : Remedy.Strong v w.gap b)
include hw l

end
end MIPStar.Connes.Terminal
