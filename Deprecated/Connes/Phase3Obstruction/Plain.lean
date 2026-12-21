import Connes.Phase3Obstruction.Plain
import Deprecated.Connes.Phase3Obstruction.Rate

/-! Declarations formerly in `Connes.Phase3Obstruction.Plain` that no main theorem uses. -/

/-! Six of the off-diagonal pairs involve exactly one of the two
fixed lamps. The remaining three pairs of moving lamps, and all five
diagonals, satisfy the ordinary product estimate. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {B : Base d} {D X : CMatrix d} {ε L : ℝ}

def plainRate (ε L : ℝ) :=
  14/512 * (4*ε^2*524000000000+32*L) + 21/512 * (8*ε^2*140000^2+32*L)

theorem plainBound (u : Raw B D ε) (r : Rate D X L) : lampPrice B X ≤ plainRate ε L := by
  obtain ⟨cd,ce,de⟩ := flatPairs u
  have a (i : Fin 5) := flatPanel u r i i (by
    rw [show ck (B.H i) (B.H i) = 1 by unfold ck; group]
    exact (WeightedNear.refl _ _).mono (by linarith only [u.pos]))
  have b := flatPanel u r 2 3 cd
  have c := flatPanel u r 2 4 ce
  have d := flatPanel u r 3 4 de
  have m := panelRate u r
  rw [plainRate,lampEval,off,diag]
  linarith only [a 0,a 1,a 2,a 3,a 4,b,c,d,
    m 0 1,m 0 2,m 0 3,m 0 4,m 1 2,m 1 3,m 1 4]

end
end MIPStar.Connes.Phase3Obstruction
