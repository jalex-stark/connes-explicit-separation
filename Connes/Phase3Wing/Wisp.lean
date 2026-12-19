import Connes.Phase3Wing.WispSteps

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Wing.Wisp
open Phase3Gap
open Square Crest Panels Twine
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def two : Fin 24 → ℕ
  | 0 => 42
  | 1 => 97
  | 2 => 142
  | 3 => 323
  | 4 => 49
  | 5 => 90
  | 6 => 360
  | 7 => 77
  | 8 => 42
  | 9 => 234
  | 10 => 42
  | 11 => 179
  | 12 => 49
  | 13 => 469
  | 14 => 324
  | 15 => 643
  | 16 => 1043
  | 17 => 343
  | 18 => 124
  | 19 => 138
  | 20 => 295
  | 21 => 42
  | 22 => 517
  | _ => 408

def three : Fin 24 → ℕ
  | 0 => 73
  | 1 => 169
  | 2 => 246
  | 3 => 826
  | 4 => 85
  | 5 => 156
  | 6 => 624
  | 7 => 134
  | 8 => 73
  | 9 => 406
  | 10 => 73
  | 11 => 311
  | 12 => 85
  | 13 => 813
  | 14 => 562
  | 15 => 1114
  | 16 => 1807
  | 17 => 595
  | 18 => 215
  | 19 => 240
  | 20 => 511
  | 21 => 73
  | 22 => 896
  | _ => 707

theorem mirror (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Arch.state Z) η (two i) (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  unfold Arch.reflect Arch.move
  have e := (show ∀ j, WispSteps.fees (Fin.castAdd 24 j)^2 +
    WispSteps.fees (Fin.natAdd 24 j)^2 ≤ two j ^ 2 by decide +kernel) i
  exact twoStep (f:=![(restore X) (Fin.castAdd 24 i),(restore X) (Fin.natAdd 24 i)])
    (g:=![(restore Y) (Fin.castAdd 24 i),(restore Y) (Fin.natAdd 24 i)])
    p e (WispSteps.restore_cost m (Fin.castAdd 24 i)) (WispSteps.restore_cost m (Fin.natAdd 24 i))

theorem rows (m : ∀ i, Moves Z η (RushWing.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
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
end MIPStar.Connes.Phase3Wing.Wisp
