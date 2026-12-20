import Connes.Dinur.TrialCost
import Connes.Dinur.LumenLimit
import Mathlib.Tactic.FinCases

/-! Dinur/paper/costproduct.tex, eq:support. Lumen prices from Signal/dual02.log.
Adapted from Signal/slot_transfer.py. Lean verifies all the inequalities. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Lumen
open Connes.Dinur Connes.Dinur.LumenRun Connes.Dinur.Transfer
set_option maxHeartbeats 1500000

/-- The four coefficients for the ten Lumen rows (eq:support). -/
def rates : Rates :=
  ⟨181220081/260677842120, 8500887/50000000, 28451552717/4496692776570, 34575497/20000000,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Lumen support price for cut `c0` with `h = 81/80` (eq:support). -/
def price0 : Price := ⟨81/80, 4564907633/100000000, 221753/100000000⟩

/-- Verify the Lumen price and charge for row 0 (eq:support). -/
private theorem pay0 : Admissible 6278 rates price0 c0 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c0]
  · norm_num [c0]
  · norm_num [c0]
  · constructor <;> norm_num [H, B, price0, rates, c0]

/-- Lumen support price for cut `c1` with `h = 49/47` (eq:support). -/
def price1 : Price := ⟨49/47, 139083929/10000000, 99997/25000000⟩

/-- Verify the Lumen price and charge for row 1 (eq:support). -/
private theorem pay1 : Admissible 6278 rates price1 c1 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c1]
  · norm_num [c1]
  · norm_num [c1]
  · constructor <;> norm_num [H, B, price1, rates, c1]

/-- Lumen support price for cut `c2` with `h = 30/29` (eq:support). -/
def price2 : Price := ⟨30/29, 1699768629/100000000, 362231/100000000⟩

/-- Verify the Lumen price and charge for row 2 (eq:support). -/
private theorem pay2 : Admissible 6278 rates price2 c2 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c2]
  · norm_num [c2]
  · norm_num [c2]
  · constructor <;> norm_num [H, B, price2, rates, c2]

/-- Lumen support price for cut `c3` with `h = 31/27` (eq:support). -/
def price3 : Price := ⟨31/27, 54400227/12500000, 28217/4000000⟩

/-- Verify the Lumen price and charge for row 3 (eq:support). -/
private theorem pay3 : Admissible 6278 rates price3 c3 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c3]
  · norm_num [c3]
  · norm_num [c3]
  · constructor <;> norm_num [H, B, price3, rates, c3]

/-- Lumen support price for cut `c4` with `h = 11/10` (eq:support). -/
def price4 : Price := ⟨11/10, 316460989/50000000, 2299/390625⟩

/-- Verify the Lumen price and charge for row 4 (eq:support). -/
private theorem pay4 : Admissible 6278 rates price4 c4 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c4]
  · norm_num [c4]
  · norm_num [c4]
  · constructor <;> norm_num [H, B, price4, rates, c4]

/-- Lumen support price for cut `c5` with `h = 41/31` (eq:support). -/
def price5 : Price := ⟨41/31, 235435921/100000000, 943627/100000000⟩

/-- Verify the Lumen price and charge for row 5 (eq:support). -/
private theorem pay5 : Admissible 6278 rates price5 c5 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c5]
  · norm_num [c5]
  · norm_num [c5]
  · constructor <;> norm_num [H, B, price5, rates, c5]

/-- Lumen support price for cut `c6` with `h = 9/4` (eq:support). -/
def price6 : Price := ⟨9/4, 119767847/100000000, 1280631/100000000⟩

/-- Verify the Lumen price and charge for row 6 (eq:support). -/
private theorem pay6 : Admissible 6278 rates price6 c6 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c6]
  · norm_num [c6]
  · norm_num [c6]
  · constructor <;> norm_num [H, B, price6, rates, c6]

/-- Lumen support price for cut `c7` with `h = 19/9` (eq:support). -/
def price7 : Price := ⟨19/9, 15497443/12500000, 315361/25000000⟩

/-- Verify the Lumen price and charge for row 7 (eq:support). -/
private theorem pay7 : Admissible 6278 rates price7 c7 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c7]
  · norm_num [c7]
  · norm_num [c7]
  · constructor <;> norm_num [H, B, price7, rates, c7]

/-- Lumen support price for cut `c8` with `h = 27/25` (eq:support). -/
def price8 : Price := ⟨27/25, 386593777/50000000, 133451/25000000⟩

/-- Verify the Lumen price and charge for row 8 (eq:support). -/
private theorem pay8 : Admissible 6278 rates price8 c8 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c8]
  · norm_num [c8]
  · norm_num [c8]
  · constructor <;> norm_num [H, B, price8, rates, c8]

/-- Lumen support price for cut `c9` with `h = 37/36` (eq:support). -/
def price9 : Price := ⟨37/36, 418597277/20000000, 326751/100000000⟩

/-- Verify the Lumen price and charge for row 9 (eq:support). -/
private theorem pay9 : Admissible 6278 rates price9 c9 := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [c9]
  · norm_num [c9]
  · norm_num [c9]
  · constructor <;> norm_num [H, B, price9, rates, c9]

/-- Prices are indexed in precisely the order of LumenRun.cuts (eq:support). -/
def prices : Fin 10 → Price :=
  ![price0,price1,price2,price3,price4,price5,price6,price7,price8,price9]

/-- Each price entails the corresponding affine cut for the original count certificate
(eq:support). -/
theorem checked (i : Fin 10) : Admissible 6278 rates (prices i) (cuts i) := by
  fin_cases i
  · exact pay0
  · exact pay1
  · exact pay2
  · exact pay3
  · exact pay4
  · exact pay5
  · exact pay6
  · exact pay7
  · exact pay8
  · exact pay9

#print axioms checked
end MIPStar.GapFormal.Signal.Lumen
