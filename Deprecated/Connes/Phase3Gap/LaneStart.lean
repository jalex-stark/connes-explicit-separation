import Connes.Phase3Gap.LaneStart
import Deprecated.Connes.FocusWitness

/-! Declarations formerly in `Connes.Phase3Gap.LaneStart` that no main theorem uses. -/

/-! A side and its reference shift are tested against the identical
mask. Compare before returning from that mask to Alice's two corners. -/
namespace MIPStar.Connes.Phase3Gap.Lane
open Square Square.Attempt Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {s : Attempt c T ε} {V : U d}

theorem close {p : ℕ} (h : Clear s p x i j) :
    AtVec s.Z (p*ε) (s.ray x i j false) 1 := by
  simpa only [add_zero] using Step.same h (Step.one _)

end
end MIPStar.Connes.Phase3Gap.Lane
