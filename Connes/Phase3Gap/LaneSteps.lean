import Connes.Phase3Gap.LaneBraid
import Connes.Phase3Gap.PricesL2

/-! Pay each letter only where it actually occurs. The generator at
index 3 is the only one which moves the third sheet. -/
namespace MIPStar.Connes.Phase3Gap.LaneSteps
open Square Crest Braid Panels
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def fees : Fin 48 → ℕ
  | 0 => 28
  | 1 => 33
  | 2 => 28
  | 3 => 305
  | 4 => 67
  | 5 => 28
  | 6 => 28
  | 7 => 33
  | 8 => 54
  | 9 => 120
  | 10 => 108
  | 11 => 190
  | 12 => 28
  | 13 => 123
  | 14 => 164
  | 15 => 84
  | 16 => 220
  | 17 => 201
  | 18 => 84
  | 19 => 162
  | 20 => 94
  | 21 => 38
  | 22 => 151
  | 23 => 95
  | 24 => 28
  | 25 => 33
  | 26 => 28
  | 27 => 89
  | 28 => 67
  | 29 => 28
  | 30 => 28
  | 31 => 33
  | 32 => 54
  | 33 => 120
  | 34 => 108
  | 35 => 190
  | 36 => 28
  | 37 => 123
  | 38 => 164
  | 39 => 84
  | 40 => 220
  | 41 => 201
  | 42 => 84
  | 43 => 162
  | 44 => 94
  | 45 => 38
  | 46 => 151
  | _ => 95

variable (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i))
include m

theorem restore_cost (i : Fin 48) : Moves Z η (fees i) (restore X i) (restore Y i) := by
  fin_cases i
  · exact (m 0)
  · exact (m 1)
  · exact (m 2)
  · exact (((((m 9).mul (m 10).inv).mul (m 2).inv).mul (m 1)).mul (m 9).inv)
  · exact (m 3)
  · exact (m 4)
  · exact (m 5)
  · exact (m 6)
  · exact (m 7)
  · exact (((m 1).mul (m 7)).mul (m 1).inv)
  · exact (m 9)
  · exact ((((m 0).mul (m 3)).mul (m 0).inv).mul (m 3).inv)
  · exact (m 11)
  · exact (((m 2).mul (m 12)).mul (m 2).inv)
  · exact (((m 2).mul (m 9)).mul (m 2).inv)
  · exact (((m 2).mul (m 5)).mul (m 2).inv)
  · exact (((((m 5).mul (m 2)).mul (m 9)).mul (m 2).inv).mul
      (m 5).inv)
  · exact (((((((m 1).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv)
  · exact (((m 0).mul (m 0)).mul (m 0))
  · exact (((m 3).mul (m 0)).mul (m 3).inv)
  · exact (((m 6).mul (m 2)).mul (m 6).inv)
  · exact (m 19)
  · exact ((((m 2).mul (m 12)).mul (m 2).inv).mul (m 11))
  · exact ((m 5).mul (m 3))
  · exact (m 0)
  · exact (m 1)
  · exact (m 2)
  · exact (((m 10).inv.mul (m 2).inv).mul (m 1))
  · exact (m 3)
  · exact (m 4)
  · exact (m 5)
  · exact (m 6)
  · exact (m 7)
  · exact (((m 1).mul (m 7)).mul (m 1).inv)
  · exact (m 9).inv
  · exact ((((m 0).mul (m 3)).mul (m 0).inv).mul (m 3).inv)
  · exact (m 11)
  · exact (((m 2).mul (m 12)).mul (m 2).inv)
  · exact (((m 2).mul (m 9).inv).mul (m 2).inv)
  · exact (((m 2).mul (m 5)).mul (m 2).inv)
  · exact (((((m 5).mul (m 2)).mul (m 9).inv).mul (m 2).inv).mul (m 5).inv)
  · exact (((((((m 1).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv).mul (m 0).inv)
  · exact (((m 0).mul (m 0)).mul (m 0))
  · exact (((m 3).mul (m 0)).mul (m 3).inv)
  · exact (((m 6).mul (m 2)).mul (m 6).inv)
  · exact (m 19)
  · exact ((((m 2).mul (m 12)).mul (m 2).inv).mul (m 11))
  · exact ((m 5).mul (m 3))

#print axioms restore_cost
end
end MIPStar.Connes.Phase3Gap.LaneSteps
