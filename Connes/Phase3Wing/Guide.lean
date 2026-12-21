import Connes.Phase3Wing.Block

/-! Recover binary pairs and singletons using only the original verified
data. The expensive completed trits are needed solely by direct uses. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Prism
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k l w n m a b j r i t u : ℕ} {δ η : ℝ}
  {Q : Clip.Bits w k} {s : Scheme l w} {s' : Scheme u w} {f : Plan l w}
  {T : Rect d k} {g : Registers T Q δ}
  {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

def retained (l : ℕ) : Recipe j w → Bool
  | .both _ _ i => decide (i.val < l)
  | _ => true

def directPairs (l : ℕ) (z : Guide j w n m) : Bool :=
  (List.finRange ((n+m)*2)).all fun i => retained l (z (idxA.symm i))

theorem directPairs.at_guide (h : directPairs l z = true) (x : A n m) :
    retained l (z x) = true := by
  have t := List.all_eq_true.mp h (idxA x) (by simp)
  simpa only [Equiv.symm_apply_apply] using t

end
end MIPStar.Connes.Phase3Wing
