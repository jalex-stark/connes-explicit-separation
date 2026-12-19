import Connes.Phase3Wing.RushWing
import Connes.Phase3Gap.PricesL2

/-! Pay each letter only where it actually occurs. The generator at
index 3 is the only one which moves the third sheet. -/
namespace MIPStar.Connes.Phase3Wing.WispSteps
open Phase3Gap
open Square Crest Twine Panels
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def fees : Fin 48 → ℕ
  | 0 => 29
  | 1 => 68
  | 2 => 100
  | 3 => 255
  | 4 => 34
  | 5 => 63
  | 6 => 254
  | 7 => 54
  | 8 => 29
  | 9 => 165
  | 10 => 29
  | 11 => 126
  | 12 => 34
  | 13 => 331
  | 14 => 229
  | 15 => 454
  | 16 => 737
  | 17 => 242
  | 18 => 87
  | 19 => 97
  | 20 => 208
  | 21 => 29
  | 22 => 365
  | 23 => 288
  | 24 => 29
  | 25 => 68
  | 26 => 100
  | 27 => 197
  | 28 => 34
  | 29 => 63
  | 30 => 254
  | 31 => 54
  | 32 => 29
  | 33 => 165
  | 34 => 29
  | 35 => 126
  | 36 => 34
  | 37 => 331
  | 38 => 229
  | 39 => 454
  | 40 => 737
  | 41 => 242
  | 42 => 87
  | 43 => 97
  | 44 => 208
  | 45 => 29
  | 46 => 365
  | _ => 288

variable (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i))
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
end MIPStar.Connes.Phase3Wing.WispSteps
