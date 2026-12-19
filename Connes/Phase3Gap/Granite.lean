import Connes.Phase3Gap.LaneSteps

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Gap.Granite
open Square Crest Panels Braid
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def two : Fin 24 → ℕ
  | 0 => 40
  | 1 => 47
  | 2 => 40
  | 3 => 318
  | 4 => 95
  | 5 => 40
  | 6 => 40
  | 7 => 47
  | 8 => 77
  | 9 => 170
  | 10 => 153
  | 11 => 269
  | 12 => 40
  | 13 => 174
  | 14 => 232
  | 15 => 119
  | 16 => 312
  | 17 => 285
  | 18 => 119
  | 19 => 230
  | 20 => 133
  | 21 => 54
  | 22 => 214
  | _ => 135

def three : Fin 24 → ℕ
  | 0 => 70
  | 1 => 82
  | 2 => 70
  | 3 => 909
  | 4 => 165
  | 5 => 70
  | 6 => 70
  | 7 => 82
  | 8 => 134
  | 9 => 295
  | 10 => 266
  | 11 => 466
  | 12 => 70
  | 13 => 302
  | 14 => 402
  | 15 => 207
  | 16 => 541
  | 17 => 494
  | 18 => 207
  | 19 => 399
  | 20 => 231
  | 21 => 94
  | 22 => 371
  | _ => 234

theorem mirror (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Arch.state Z) η (two i) (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  unfold Arch.reflect Arch.move
  have e := (show ∀ j, LaneSteps.fees (Fin.castAdd 24 j)^2 +
    LaneSteps.fees (Fin.natAdd 24 j)^2 ≤ two j ^ 2 by decide +kernel) i
  exact twoStep (f:=![(restore X) (Fin.castAdd 24 i),(restore X) (Fin.natAdd 24 i)])
    (g:=![(restore Y) (Fin.castAdd 24 i),(restore Y) (Fin.natAdd 24 i)])
    p e (LaneSteps.restore_cost m (Fin.castAdd 24 i)) (LaneSteps.restore_cost m (Fin.natAdd 24 i))

theorem rows (m : ∀ i, Moves Z η (LaneBraid.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Cyclic.State Z) η (three i) (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := by
  by_cases h : i = 3
  · subst i
    have u := mirror m p 3
    have t := ((mirror m p 10).mul u.inv).mul u.inv
    simp only [Cyclic.Lift,Narrow.tripleX,Narrow.cycle,Cyclic.State]
    exact threeStep (a:=two 3) (b:=two 3) (c:=two 10+two 3+two 3) p (by decide) u u t
  · have u := mirror m p i
    simp only [Cyclic.Lift,Narrow.tripleX,if_neg h,Narrow.still,Cyclic.State]
    have a := (show ∀ j, j ≠ 3 → two j^2 + two j^2 + two j^2 ≤ three j^2 by decide +kernel) i h
    exact threeStep (a:=two i) (b:=two i) (c:=two i) p a u u u

#print axioms rows
end
end MIPStar.Connes.Phase3Gap.Granite
