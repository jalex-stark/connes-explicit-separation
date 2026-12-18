module

public import Connes.SkewHeat
public import Connes.ATCutSwing.Smoother
public import Connes.HingeGames

@[expose] public section
/-! SKEW §6. Both padded estimates use the same underlying
channel theorem. Apply the balanced extraction only once. -/
namespace MIPStar.Connes.Skew
open Crown ATCutSwing

theorem base44 : BasePair (tiny 109) (tiny 65) := by
  intro d hd B h
  exact base_pair h (by decide) le_rfl

theorem six44 : SixPair (tiny 105) (tiny 61) := by
  intro d hd B h
  exact six_pair h (by decide) le_rfl

theorem denial : Heat.Denial 105 := by
  intro d hd B h
  exact ATCutSwing.six44 six44 h

theorem no : ¬ Witness (tiny 196) := Hinge.exclude (by decide) (by decide) denial

#print axioms base44
#print axioms six44
#print axioms no
end MIPStar.Connes.Skew
