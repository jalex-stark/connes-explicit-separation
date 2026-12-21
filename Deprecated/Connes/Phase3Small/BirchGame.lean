import Connes.Phase3Small.BirchGame
import Deprecated.Connes.Phase3Small.BirchLoss

/-! Declarations formerly in `Connes.Phase3Small.BirchGame` that no main theorem uses. -/

/-! Dilation of the repaired measurements, preserving each joint
amplitude before applying the stronger board reader. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Matrix Finset AltPort
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

theorem rebuild (s : Attempt page T ε) (p : Safe s) (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧ Nonempty (Attempt table Y (43288*ε)) := by
  obtain ⟨d',k',Y,P,Q,e,h⟩ := layer (answer s) s.Q (complete s) ht
  rw [show 43288*ε = 8*(5411*ε) by ring]
  refine ⟨_,_,Y,e,⟨certify table P Q (by linarith only [s.pos]) ?_⟩⟩
  intro x y w a b z
  rw [h]
  exact cost s x y a b p w z

#print axioms rebuild
end
end MIPStar.Connes.Phase3Small.Birch
