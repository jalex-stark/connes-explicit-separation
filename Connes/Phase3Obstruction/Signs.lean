import Connes.Phase3Obstruction.Start

/-!
Use actual displacements when signing a shear triangle. The three
letters have displacement at most 12ε even when the triangle itself
is given at tolerance 22000ε. Compare Weighted/Shears.lean and
CarryShear.lean for the group identities and the path encoding.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort FiveSharp Weighted Accel ConnesSeven
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}
variable {x y z : UnitaryMatrix d}

theorem turnNear {e : ℝ} (h : WeightedNear D e x y) (z : UnitaryMatrix d) :
    WeightedNear D (e + 2*disp z D) (ad z x) (ad z y) := by
  unfold ad
  simpa only [disp_inv] using (h.left z).right z⁻¹

open RootSOS RootSOS.Witness
variable (h : Raw B D ε)
include h

end MIPStar.Connes.Phase3Obstruction
