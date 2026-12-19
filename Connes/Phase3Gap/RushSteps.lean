import Connes.Phase3Gap.RushBraid
import Connes.Phase3Gap.PricesL2

/-! Pay each letter only where it actually occurs. The generator at
index 3 is the only one which moves the third sheet. -/
namespace MIPStar.Connes.Phase3Gap.RushSteps
open Square Crest Braid Panels
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def fees : Fin 48 → ℕ
  | 0 => 29
  | 1 => 34
  | 2 => 29
  | 3 => 500
  | 4 => 88
  | 5 => 29
  | 6 => 29
  | 7 => 34
  | 8 => 99
  | 9 => 167
  | 10 => 204
  | 11 => 234
  | 12 => 29
  | 13 => 146
  | 14 => 262
  | 15 => 87
  | 16 => 320
  | 17 => 208
  | 18 => 87
  | 19 => 205
  | 20 => 97
  | 21 => 66
  | 22 => 175
  | 23 => 117
  | 24 => 29
  | 25 => 34
  | 26 => 29
  | 27 => 92
  | 28 => 88
  | 29 => 29
  | 30 => 29
  | 31 => 34
  | 32 => 99
  | 33 => 167
  | 34 => 204
  | 35 => 234
  | 36 => 29
  | 37 => 146
  | 38 => 262
  | 39 => 87
  | 40 => 320
  | 41 => 208
  | 42 => 87
  | 43 => 205
  | 44 => 97
  | 45 => 66
  | 46 => 175
  | _ => 117

variable (m : ∀ i, Moves Z η (RushBraid.fee i) (X i) (Y i)) (p : 0 ≤ η)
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

include p

theorem firstStep (i : Fin 24) :
    Moves (Arch.state Z) η 1000 (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  have t (i : Fin 48) := (restore_cost m i).weaken
    (show fees i ≤ 500 from (show ∀ j, fees j ≤ 500 by decide) i) p
  unfold Arch.reflect Arch.move
  exact twoStep (a:=500) (b:=500) p (by decide) (t (Fin.castAdd 24 i)) (t (Fin.natAdd 24 i))

theorem cycled (i : Fin 24) :
    Moves (Cyclic.State Z) η 2625 (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := by
  have u : Moves (Arch.state Z) η 509 (Arch.reflect (restore X) 3) (Arch.reflect (restore Y) 3) := by
    unfold Arch.reflect Arch.move
    exact twoStep (a:=500) (b:=92) p (by decide) (restore_cost m 3) (restore_cost m 27)
  have v : Moves (Arch.state Z) η 289 (Arch.reflect (restore X) 10) (Arch.reflect (restore Y) 10) := by
    unfold Arch.reflect Arch.move
    exact twoStep (a:=204) (b:=204) p (by decide) (restore_cost m 10) (restore_cost m 34)
  by_cases h : i = 3
  · subst i
    have y := (v.mul u.inv).mul u.inv
    simp only [Cyclic.Lift,Narrow.tripleX,Narrow.cycle,Cyclic.State]
    exact threeStep (a:=509) (b:=509) (c:=1307) p (by decide) u u y
  · have g := firstStep m p i
    simp only [Cyclic.Lift,Narrow.tripleX,if_neg h,Narrow.still,Cyclic.State]
    exact threeStep (a:=1000) (b:=1000) (c:=1000) p (by decide) g g g

#print axioms cycled
end
end MIPStar.Connes.Phase3Gap.RushSteps
