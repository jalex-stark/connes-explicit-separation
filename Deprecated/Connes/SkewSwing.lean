import Connes.SkewSwing
import Deprecated.Connes.SkewHeat
import Deprecated.Connes.ATCutSwing.Smoother

/-! Declarations formerly in `Connes.SkewSwing` that no main theorem uses. -/

/-! SKEW §6. Both padded estimates use the same underlying
channel theorem. Apply the balanced extraction only once. -/
namespace MIPStar.Connes.Skew
open Crown ATCutSwing

theorem base44 : BasePair (tiny 109) (tiny 65) := by
  intro d hd B h
  exact base_pair h (by decide) le_rfl

#print axioms base44
end MIPStar.Connes.Skew
