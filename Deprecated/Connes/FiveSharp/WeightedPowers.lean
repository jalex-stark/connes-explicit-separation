import Connes.FiveSharp.WeightedPowers
import Deprecated.Connes.CrownWeak

/-! Declarations formerly in `Connes.FiveSharp.WeightedPowers` that no main theorem uses. -/

/-!
# Weighted bounds on all 19 powers and their inverses

The section identities follow CrownHeis and CrownPowers. The weighted
estimates keep track of the cost of each right suffix. For the words used
by the lift, every exponent is at most 18.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid AltPort ConnesSeven

variable {d : ℕ} {D : CMatrix d} {x y : UnitaryMatrix d} {θ : ℝ}

namespace WeightedLocal

variable (p : WeightedLocal D θ x y)
include p

theorem powers (n i j k : F) :
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * x ^ n.val)
      (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * y ^ n.val)
      (section19 x y i (j+n) k) := by
  have h := p.power_bound n i j k
  have l : 320000 * θ ≤ 2 ^ 19 * θ := by linarith only [p.pos]
  exact ⟨h.1.mono l, h.2.mono l⟩

theorem inverse_powers (n i j k : F) :
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * (x ^ n.val)⁻¹)
      (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (2 ^ 19 * θ) (section19 x y i j k * (y ^ n.val)⁻¹)
      (section19 x y i (j-n) k) := by
  have a := (p.power_bound n (i-n) j (k+n*j)).1.symm.right (x ^ n.val)⁻¹
  have b := (p.power_bound n i (j-n) k).2.symm.right (y ^ n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  exact ⟨a.mono (by linarith only [p.pos, disp_digit p.dx n]),
    b.mono (by linarith only [p.pos, disp_digit p.dy n])⟩

end WeightedLocal
end MIPStar.Connes.FiveSharp
