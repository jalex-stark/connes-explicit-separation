import Connes.Phase3Gap.SpinSteps

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Gap.Spoke
open Square Crest Panels BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def two : Fin 24 → ℕ
  | 0 => 266929
  | 1 => 1334
  | 2 => 451662
  | 3 => 3273519
  | 4 => 893574
  | 5 => 2233100
  | 6 => 2761771
  | 7 => 295055
  | 8 => 763496
  | 9 => 766163
  | 10 => 449606
  | 11 => 2321005
  | 12 => 5018974
  | 13 => 10609827
  | 14 => 1352929
  | 15 => 3665095
  | 16 => 6876471
  | 17 => 1602906
  | 18 => 800786
  | 19 => 2054076
  | 20 => 1041771
  | 21 => 1237676
  | 22 => 15628800
  | _ => 3655345

def three : Fin 24 → ℕ
  | 0 => 462335
  | 1 => 2311
  | 2 => 782302
  | 3 => 8389570
  | 4 => 1547716
  | 5 => 3867843
  | 6 => 4783528
  | 7 => 511051
  | 8 => 1322414
  | 9 => 1327034
  | 10 => 778741
  | 11 => 4020099
  | 12 => 8693118
  | 13 => 18376760
  | 14 => 2343342
  | 15 => 6348131
  | 16 => 11910398
  | 17 => 2776315
  | 18 => 1387003
  | 19 => 3557764
  | 20 => 1804401
  | 21 => 2143718
  | 22 => 27069876
  | _ => 6331244

theorem mirror (m : ∀ i, Moves Z η (Spin.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Arch.state Z) η (two i) (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  unfold Arch.reflect Arch.move
  have e := (show ∀ j, SpinSteps.prices (Fin.castAdd 24 j)^2 +
    SpinSteps.prices (Fin.natAdd 24 j)^2 ≤ two j ^ 2 by decide +kernel) i
  exact twoStep (f:=![(restore X) (Fin.castAdd 24 i),(restore X) (Fin.natAdd 24 i)])
    (g:=![(restore Y) (Fin.castAdd 24 i),(restore Y) (Fin.natAdd 24 i)])
    p e (SpinSteps.priced m (Fin.castAdd 24 i)) (SpinSteps.priced m (Fin.natAdd 24 i))

theorem rows (m : ∀ i, Moves Z η (Spin.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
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

theorem allMirrors {X : Fin 24 → U d} {Y : Fin 24 → U k}
    (m : ∀ i, Moves Z η (three i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 27) :
    Moves Z η 28000000 (expand X i) (expand Y i) := by
  fin_cases i
  · exact (m 0).weaken (by decide) p
  · exact (m 1).weaken (by decide) p
  · exact (m 2).weaken (by decide) p
  · exact (m 3).weaken (by decide) p
  · exact (m 4).weaken (by decide) p
  · exact (m 5).weaken (by decide) p
  · exact (m 6).weaken (by decide) p
  · exact (((m 1).inv.mul (m 5)).mul (m 1)).weaken (by decide) p
  · exact (m 7).weaken (by decide) p
  · exact (((m 1).inv.mul (m 2)).mul (m 1)).weaken (by decide) p
  · exact (m 8).weaken (by decide) p
  · exact (m 9).weaken (by decide) p
  · exact (m 10).weaken (by decide) p
  · exact (m 11).weaken (by decide) p
  · exact (m 12).weaken (by decide) p
  · exact (m 13).weaken (by decide) p
  · exact (m 14).weaken (by decide) p
  · exact (m 15).weaken (by decide) p
  · exact (m 16).weaken (by decide) p
  · exact (m 18).weaken (by decide) p
  · exact ((m 18).mul (m 18)).weaken (by decide) p
  · exact ((m 4).mul (m 0)).weaken (by decide) p
  · exact ((m 7).mul (m 2)).weaken (by decide) p
  · exact ((((m 1).inv.mul (m 2)).mul (m 1)).mul (m 7)).weaken (by decide) p
  · exact ((m 8).mul (m 9)).weaken (by decide) p
  · exact (m 22).weaken (by decide) p
  · exact (m 23).weaken (by decide) p

#print axioms rows
#print axioms allMirrors
end
end MIPStar.Connes.Phase3Gap.Spoke
