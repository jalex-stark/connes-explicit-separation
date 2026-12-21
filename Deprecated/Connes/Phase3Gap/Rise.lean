import Connes.Phase3Gap.RushSteps
import Deprecated.Connes.Phase3Gap.Chord
import Deprecated.Connes.FocusWitness

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Gap.Rise
open Square Crest Panels Braid
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def two : Fin 24 → ℕ
  | 0 => 42
  | 1 => 49
  | 2 => 42
  | 3 => 509
  | 4 => 125
  | 5 => 42
  | 6 => 42
  | 7 => 49
  | 8 => 141
  | 9 => 237
  | 10 => 289
  | 11 => 331
  | 12 => 42
  | 13 => 207
  | 14 => 371
  | 15 => 124
  | 16 => 453
  | 17 => 295
  | 18 => 124
  | 19 => 290
  | 20 => 138
  | 21 => 94
  | 22 => 248
  | _ => 166

def three : Fin 24 → ℕ
  | 0 => 73
  | 1 => 85
  | 2 => 73
  | 3 => 1493
  | 4 => 217
  | 5 => 73
  | 6 => 73
  | 7 => 85
  | 8 => 245
  | 9 => 411
  | 10 => 501
  | 11 => 574
  | 12 => 73
  | 13 => 359
  | 14 => 643
  | 15 => 215
  | 16 => 785
  | 17 => 511
  | 18 => 215
  | 19 => 503
  | 20 => 240
  | 21 => 163
  | 22 => 430
  | _ => 288

theorem mirror (m : ∀ i, Moves Z η (RushBraid.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Arch.state Z) η (two i) (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  unfold Arch.reflect Arch.move
  have e := (show ∀ j, RushSteps.fees (Fin.castAdd 24 j)^2 +
    RushSteps.fees (Fin.natAdd 24 j)^2 ≤ two j ^ 2 by decide +kernel) i
  exact twoStep (f:=![(restore X) (Fin.castAdd 24 i),(restore X) (Fin.natAdd 24 i)])
    (g:=![(restore Y) (Fin.castAdd 24 i),(restore Y) (Fin.natAdd 24 i)])
    p e (RushSteps.restore_cost m (Fin.castAdd 24 i)) (RushSteps.restore_cost m (Fin.natAdd 24 i))

theorem rows (m : ∀ i, Moves Z η (RushBraid.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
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

end
end MIPStar.Connes.Phase3Gap.Rise
