module

public import Connes.CapPrice.Bill

@[expose] public section
/-!
# Repricing the greedy matching

OneMatch prices incorporate a factor of 128 for the long power.
The short radius uses just 9/8 times the original defect. Its
weight and the trace of the discarded vertices are exclusive.
-/
namespace MIPStar.Connes.CapPrice
open ShortBand (Data discard)
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

open Terminal (Window)
open QuickMatch (Control)
open OneMatch (price base costs greedy covered)

variable {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m} {w : Window} {g : ℝ}

def budget (w : Window) := 9/1024 * unitCost w

end
end MIPStar.Connes.CapPrice
