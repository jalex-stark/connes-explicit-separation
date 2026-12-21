import Deprecated.Connes.Phase3Wing.Reading
import Deprecated.Connes.Phase3Wing.FareTwine
import Connes.Phase3Gap.PricesL2
import Deprecated.Connes.Phase3Gap.Chord

/-! Mirror widths for the two and three copies in the Twine reader. -/
namespace MIPStar.Connes.Phase3Wing
open Square Crest Twine Phase3Gap
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

theorem narrow (m : ∀ i, Moves Z η (FareTwine.fee i) (X i) (Y i))
    (p : 0 ≤ η) (i : Fin 20) : Step (2004*η) Z Z (X i) (Y i) :=
  (m i).weaken (show FareTwine.fee i ≤ 2004 from (show ∀ j, FareTwine.fee j ≤ 2004 by decide) i) p

theorem cycled (m : ∀ i, Moves Z η (FareTwine.fee i) (X i) (Y i)) (p : 0 ≤ η) (i : Fin 24) :
    Moves (Cyclic.State Z) η 105000 (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := by
  have r (i : Fin 48) : Moves Z η 14028 (restore X i) (restore Y i) :=
    (mirrors (narrow m p) (by positivity) i).mono (by push_cast; linarith)
  have first (i : Fin 24) :
      Moves (Arch.state Z) η 20000 (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
    unfold Arch.reflect Arch.move
    exact Panels.twoStep (a:=14028) (b:=14028) p (by decide)
      (r (Fin.castAdd 24 i)) (r (Fin.natAdd 24 i))
  by_cases h : i = 3
  · subst i
    have y := ((first 10).mul (first 3).inv).mul (first 3).inv
    simp only [Cyclic.Lift,Narrow.tripleX,Narrow.cycle,Cyclic.State]
    exact Panels.threeStep (a:=20000) (b:=20000) (c:=60000) p (by decide)
      (first 3) (first 3) y
  · have g := first i
    simp only [Cyclic.Lift,Narrow.tripleX,if_neg h,Narrow.still,Cyclic.State]
    exact Panels.threeStep (a:=20000) (b:=20000) (c:=20000) p (by decide) g g g

end
end MIPStar.Connes.Phase3Wing
