import Connes.Weighted.Relations
import Deprecated.Connes.CrownWeak

/-! Declarations formerly in `Connes.Weighted.Relations` that no main theorem uses. -/

/-! Weighted group rewrites for the order-three rotations and the
centralities of opposite generator pairs. -/

namespace MIPStar.Connes.Weighted

open Crown ConnesSeven AltPort

variable {d : ℕ} {D : CMatrix d} {x y z : UnitaryMatrix d} {α β : ℝ}

theorem inverse_first (h : Measured D α (ck x y) 1) :
    Measured D (3*α + 2*disp x D) (ck x⁻¹ y) 1 := by
  have m := h.inv.conj x⁻¹
  rw [inv_one, ad_one, disp_inv,
    show ad x⁻¹ (ck x y)⁻¹ = ck x⁻¹ y by unfold ck ad; group] at m
  exact m

theorem inverse_second (h : Measured D α (ck x y) 1) :
    Measured D (3*α + 2*disp y D) (ck x y⁻¹) 1 := by
  have m := h.inv.conj y⁻¹
  rw [inv_one, ad_one, disp_inv,
    show ad y⁻¹ (ck x y)⁻¹ = ck x y⁻¹ by unfold ck ad; group] at m
  exact m

end MIPStar.Connes.Weighted
