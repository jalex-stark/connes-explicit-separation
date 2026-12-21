import Connes.Phase3Gap.Spin
import Connes.Phase3Gap.PricesL2

/-! Bound all generator steps, and separately the dozen needed
in the shorter chord estimates. The latter omit the cycled index. -/
namespace MIPStar.Connes.Phase3Gap.SpinSteps
open Square Crest BlockBias.Saber Panels
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def prices : Fin 48 → ℕ
  | 0 => 188747
  | 1 => 943
  | 2 => 319373
  | 3 => 2610710
  | 4 => 631852
  | 5 => 1579040
  | 6 => 1952867
  | 7 => 208635
  | 8 => 539873
  | 9 => 541759
  | 10 => 317919
  | 11 => 1641198
  | 12 => 3548950
  | 13 => 7502280
  | 14 => 956665
  | 15 => 2591613
  | 16 => 4862399
  | 17 => 1133425
  | 18 => 566241
  | 19 => 1452451
  | 20 => 736643
  | 21 => 875169
  | 22 => 11051230
  | 23 => 2584719
  | 24 => 188747
  | 25 => 943
  | 26 => 319373
  | 27 => 1974872
  | 28 => 631852
  | 29 => 1579040
  | 30 => 1952867
  | 31 => 208635
  | 32 => 539873
  | 33 => 541759
  | 34 => 317919
  | 35 => 1641198
  | 36 => 3548950
  | 37 => 7502280
  | 38 => 956665
  | 39 => 2591613
  | 40 => 4862399
  | 41 => 1133425
  | 42 => 566241
  | 43 => 1452451
  | 44 => 736643
  | 45 => 875169
  | 46 => 11051230
  | _ => 2584719

variable (m : ∀ i, Moves Z η (Spin.fee i) (X i) (Y i)) (p : 0 ≤ η)
include m

theorem priced (i : Fin 48) : Moves Z η (prices i) (restore X i) (restore Y i) := by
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

include p

end
end MIPStar.Connes.Phase3Gap.SpinSteps
