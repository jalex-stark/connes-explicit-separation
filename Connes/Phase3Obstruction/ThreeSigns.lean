import Connes.Phase3Obstruction.Triads

/-! Carry the sharper triangle errors through the signing and
insertion estimates of Signs. -/
namespace MIPStar.Connes.Phase3Obstruction.Central
open Crown AltPort FiveSharp Weighted Accel ConnesSeven
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}
variable {x y z : UnitaryMatrix d}

theorem undoNear (h : WeightedNear D (3400*ε) (ck x z) 1)
    (hx : disp x D ≤ 12*ε) (hz : disp z D ≤ 12*ε) :
    WeightedNear D (3448*ε) (ad x⁻¹ z) z := by
  have l := h.right z
  rw [show ck x z * z = ad x z by unfold ck ad; group,one_mul] at l
  have t := turnNear l.symm x⁻¹
  rw [ad_cancel',disp_inv] at t
  exact t.mono (by linarith only [hx,hz])

open RootSOS RootSOS.Witness
variable (h : Raw B D ε)
include h

end MIPStar.Connes.Phase3Obstruction.Central
