import Connes.Phase3Gap.SpinSteps
import Deprecated.Connes.Phase3Gap.Spin

/-! Declarations formerly in `Connes.Phase3Gap.SpinSteps` that no main theorem uses. -/

/-! Bound all generator steps, and separately the dozen needed
in the shorter chord estimates. The latter omit the cycled index. -/
namespace MIPStar.Connes.Phase3Gap.SpinSteps
open Square Crest BlockBias.Saber Panels
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}

def needed (i : Fin 24) : Bool := [0,1,2,4,5,7,8,9,11,19,20,21].contains i

def keep {n : ℕ} (U : Fin 24 → Square.U n) (i : Fin 24) := if needed i then U i else 1

variable (m : ∀ i, Moves Z η (Spin.fee i) (X i) (Y i)) (p : 0 ≤ η)
include m

include p

theorem reflected (i : Fin 24) :
    Moves (Arch.state Z) η 17000000 (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
  have t (i : Fin 48) := (priced m i).weaken
    (show prices i ≤ 11500000 from (show ∀ j, prices j ≤ 11500000 by decide +kernel) i) p
  unfold Arch.reflect Arch.move
  exact twoStep (a:=11500000) (b:=11500000) p (by decide) (t (Fin.castAdd 24 i)) (t (Fin.natAdd 24 i))

theorem full (i : Fin 24) :
    Moves (Cyclic.State Z) η 99750000 (Cyclic.Lift (restore X) i) (Cyclic.Lift (restore Y) i) := by
  by_cases h : i = 3
  · subst i
    have u := reflected m p 3
    have y := ((reflected m p 10).mul u.inv).mul u.inv
    simp only [Cyclic.Lift,Narrow.tripleX,Narrow.cycle,Cyclic.State]
    exact threeStep (a:=17000000) (b:=17000000) (c:=51000000) p (by decide) u u y
  · have g := reflected m p i
    simp only [Cyclic.Lift,Narrow.tripleX,if_neg h,Narrow.still,Cyclic.State]
    exact threeStep (a:=17000000) (b:=17000000) (c:=17000000) p (by decide) g g g

theorem restricted (i : Fin 24) :
    Moves (Cyclic.State Z) η 7875000
      (keep (Cyclic.Lift (restore X)) i) (keep (Cyclic.Lift (restore Y)) i) := by
  by_cases hi : needed i = true
  · obtain ⟨h,a,b⟩ := (show ∀ j, needed j = true →
        j ≠ 3 ∧ prices (Fin.castAdd 24 j) ≤ 2100000 ∧ prices (Fin.natAdd 24 j) ≤ 2100000
      by decide +kernel) i hi
    have g : Moves (Arch.state Z) η 3000000
        (Arch.reflect (restore X) i) (Arch.reflect (restore Y) i) := by
      unfold Arch.reflect Arch.move
      exact twoStep (a:=2100000) (b:=2100000) p (by decide)
        ((priced m _).weaken a p) ((priced m _).weaken b p)
    simp only [keep,if_pos hi,Cyclic.Lift,Narrow.tripleX,if_neg h,Narrow.still,Cyclic.State]
    exact threeStep (a:=3000000) (b:=3000000) (c:=3000000) p (by decide) g g g
  · simp only [keep,if_neg hi]
    exact (Step.one _).mono (by positivity)

#print axioms full
#print axioms restricted
end
end MIPStar.Connes.Phase3Gap.SpinSteps
