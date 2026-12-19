import Connes.Phase3Obstruction.ModelBudget

/-! Price the lamps as in PositiveRate, using the conjugate models on
the seven non-flat panels. Charges and all other tests are unchanged. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open Central.Exchange (Combo combo)
open Central (axisTest centerTest axes corners)
open Positive (lampCost lampCostEq evalLamp)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X D : CMatrix d} {B : Base d} {ε L : ℝ}

def rateLamp (ε L : ℝ) :=
  1/262144 * ((7*(4*ε^2*21400000000+32*L) + 3*(8*(140000*ε)^2+32*L)) +
    2*5*(2*(300*ε)^2+8*L) + 31*3*(2*(340*ε)^2+8*L))

theorem boundLamp (u : Raw B D ε) (r : Combo D X L) : lampCost B X ≤ rateLamp ε L := by
  obtain ⟨cd,ce,de⟩ := flatPairs u
  have a (i : Fin 5) : axisTest B i X ≤ 2*(300*ε)^2+8*L := r.1 (u.orders i)
  have b := flatPanel u r.1 2 3 cd
  have c := flatPanel u r.1 2 4 ce
  have d := flatPanel u r.1 3 4 de
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := reps u
  have m := panelRate u r.1
  have l : centerTest B 2 3 X ≤ 2*(340*ε)^2+8*L := r.1 cd
  have k : centerTest B 2 4 X ≤ 2*(340*ε)^2+8*L := r.1 ce
  have t : centerTest B 3 4 X ≤ 2*(340*ε)^2+8*L := r.1 de
  rw [lampCostEq,evalLamp,rateLamp,off,axes,corners]
  linarith only [m 0 1 h1,m 0 2 h2,m 0 3 h3,m 0 4 h4,m 1 2 h5,m 1 3 h6,m 1 4 h7,
    a 0,a 1,a 2,a 3,a 4,b,c,d,l,k,t]

#print axioms boundLamp
end
end MIPStar.Connes.Phase3Obstruction.Model
