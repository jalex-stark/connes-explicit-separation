import Connes.Phase3Gap.EstuarySectorSteps

/-! Compute the mirror error of each generator under the two
lifts. Only slot three moves between the three sheets. -/
namespace MIPStar.Connes.Phase3Gap.Estuary
open Square Crest Panels BlockBias.Saber
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def two : Fin 24 → ℕ
  | 0 => 29031
  | 1 => 343
  | 2 => 118821
  | 3 => 379358
  | 4 => 50013
  | 5 => 447585
  | 6 => 451160
  | 7 => 107069
  | 8 => 127898
  | 9 => 128582
  | 10 => 109893
  | 11 => 158087
  | 12 => 958358
  | 13 => 1467759
  | 14 => 347535
  | 15 => 688802
  | 16 => 1249854
  | 17 => 174529
  | 18 => 87093
  | 19 => 129056
  | 20 => 332959
  | 21 => 236979
  | 22 => 2426116
  | _ => 501172

def three : Fin 24 → ℕ
  | 0 => 50284
  | 1 => 595
  | 2 => 205805
  | 3 => 1020935
  | 4 => 86626
  | 5 => 775240
  | 6 => 781433
  | 7 => 185449
  | 8 => 221526
  | 9 => 222711
  | 10 => 190341
  | 11 => 273815
  | 12 => 1659925
  | 13 => 2542234
  | 14 => 601949
  | 15 => 1193041
  | 16 => 2164811
  | 17 => 302294
  | 18 => 150850
  | 19 => 223532
  | 20 => 576702
  | 21 => 410460
  | 22 => 4202157
  | _ => 868056

theorem mirror (m : ∀ i, Moves Z η (EstuarySector.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Arch.state Z) η (two i) (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  unfold Arch.reflect Arch.move
  have e := (show ∀ j, EstuarySectorSteps.prices (Fin.castAdd 24 j)^2 +
    EstuarySectorSteps.prices (Fin.natAdd 24 j)^2 ≤ two j ^ 2 by decide +kernel) i
  exact twoStep (f:=![(restore X) (Fin.castAdd 24 i),(restore X) (Fin.natAdd 24 i)])
    (g:=![(restore Y) (Fin.castAdd 24 i),(restore Y) (Fin.natAdd 24 i)])
    p e (EstuarySectorSteps.priced m (Fin.castAdd 24 i)) (EstuarySectorSteps.priced m (Fin.natAdd 24 i))

theorem rows (m : ∀ i, Moves Z η (EstuarySector.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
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
end MIPStar.Connes.Phase3Gap.Estuary
