import Connes.Phase3Gap.EstuarySector
import Connes.Phase3Gap.PricesL2

/-! Bound all generator steps, and separately the dozen needed
in the shorter chord estimates. The latter omit the cycled index. -/
namespace MIPStar.Connes.Phase3Gap.EstuarySectorSteps
open Square Crest BlockBias.Saber Panels
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def prices : Fin 48 → ℕ
  | 0 => 20528
  | 1 => 242
  | 2 => 84019
  | 3 => 334451
  | 4 => 35364
  | 5 => 316490
  | 6 => 319018
  | 7 => 75709
  | 8 => 90437
  | 9 => 90921
  | 10 => 77706
  | 11 => 111784
  | 12 => 677661
  | 13 => 1037862
  | 14 => 245744
  | 15 => 487056
  | 16 => 883780
  | 17 => 123410
  | 18 => 61584
  | 19 => 91256
  | 20 => 235437
  | 21 => 167569
  | 22 => 1715523
  | 23 => 354382
  | 24 => 20528
  | 25 => 242
  | 26 => 84019
  | 27 => 179039
  | 28 => 35364
  | 29 => 316490
  | 30 => 319018
  | 31 => 75709
  | 32 => 90437
  | 33 => 90921
  | 34 => 77706
  | 35 => 111784
  | 36 => 677661
  | 37 => 1037862
  | 38 => 245744
  | 39 => 487056
  | 40 => 883780
  | 41 => 123410
  | 42 => 61584
  | 43 => 91256
  | 44 => 235437
  | 45 => 167569
  | 46 => 1715523
  | _ => 354382

variable (m : ∀ i, Moves Z η (EstuarySector.fee i) (X i) (Y i))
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

#print axioms priced
end
end MIPStar.Connes.Phase3Gap.EstuarySectorSteps
