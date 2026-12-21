import Connes.CrestCyclic

/-! In the two boards the cyclic relations already involve the common
root. Use those relations before making the 48-letter substitution.
The lifted walk will only need the four conclusions, never the root. -/
namespace MIPStar.Connes.Phase3Gap.Cyclic
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1600000

structure Basic (R : U d → U d → Prop) (X : Fin 20 → U d) : Prop where
  lamp : R (X 9 * X 16 * (X 9)⁻¹ * (X 16)⁻¹) 1
  third : R (X 16 * X 16 * X 16 * (X 0)⁻¹) 1
  ninth : R (X 0 * X 0 * X 0 * (X 17)⁻¹) 1
  total : R (X 17 * X 16 * X 17 * (X 1)⁻¹) 1
  law : R (X 1 * X 1 * X 1) 1

structure Core (R : U d → U d → Prop) (z a r i : U d) : Prop where
  lamp_a : R (z*a*z⁻¹*a⁻¹) 1
  lamp_r : R (z*r*z⁻¹*r⁻¹) 1
  rot : R (r*a*r⁻¹*a⁻¹) 1
  ord : R (i*i*(i*i)*(i*i)*a) 1

variable (m : ∀ i, Moves Z η 1 (X i) (Y i))
  (h : Basic (Bound Z η 48) X) (p : 0 ≤ η)
include m h

end
end MIPStar.Connes.Phase3Gap.Cyclic
