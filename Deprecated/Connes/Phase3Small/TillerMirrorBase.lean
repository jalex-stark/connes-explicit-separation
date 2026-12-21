import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.MoorFirst

/-! Two formerly hidden Bob signals can be described in the original
strategy by transports along other, already controlled paths. -/
namespace MIPStar.Connes.Phase3Small.Tiller
open Square Matrix Weft Crew Oar
open Moor (lo hi)
open Braid.Frame (table)
open Win (sign side)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
  (s : Attempt (page first) T ε) (safe : Safe s)

theorem same7 : Step ε T T ((s.P 7).row 0) (s.B 10) := by
  have k := (s.test 7 10 (by decide)).signs (fun a => sign a 0) (fun b => sign b 1)
    (fun i j u => u) (by decide)
  exact k.mono (by linarith)

abbrev gate34 := (s.P 34).row 1

theorem turn03 : Step (23*ε) (s.frame.atC 0) (s.frame.atC 3) (gate34 s) (s.B 15) := by
  have h := Moor.c15_03 s 34 false Moor.e34_03
  rw [Attempt.edge,Moor.e34_03.sum,Obs.shift_move,twist,if_neg (by decide),Nat.cast_ofNat] at h
  exact h

theorem turn12 : Step (23*ε) (s.frame.atC 1) (s.frame.atC 2) (gate34 s) (s.B 15) := by
  have h := Moor.c15_12 s 34 false Moor.e34_12
  rw [Attempt.edge,Moor.e34_12.sum,Obs.shift_move,twist,if_neg (by decide),Nat.cast_ofNat] at h
  exact h

theorem turn21 : Step (23*ε) (s.frame.atC 2) (s.frame.atC 1) (gate34 s) (s.B 15) := by
  have h := (turn12 s).inv
  rwa [s.B_inv,show (gate34 s)⁻¹ = gate34 s from Obs.spin_inv _ _] at h

theorem turn30 : Step (23*ε) (s.frame.atC 3) (s.frame.atC 0) (gate34 s) (s.B 15) := by
  have h := (turn03 s).inv
  rwa [s.B_inv,show (gate34 s)⁻¹ = gate34 s from Obs.spin_inv _ _] at h

theorem up : Step (46*ε) (lo s) (hi s) (gate34 s) (s.B 15) := by
  rw [Step,L,R,lo,hi,Matrix.mul_add,Matrix.add_mul,add_comm (s.frame.atC 1 * _)]
  exact (Square.Close.add (turn03 s) (turn21 s)).mono (by linarith)

theorem down : Step (46*ε) (hi s) (lo s) (gate34 s) (s.B 15) := by
  have h := (up s).inv
  rwa [s.B_inv,show (gate34 s)⁻¹ = gate34 s from Obs.spin_inv _ _] at h

end
end MIPStar.Connes.Phase3Small.Tiller
