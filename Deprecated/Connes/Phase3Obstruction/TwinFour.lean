import Deprecated.Connes.Phase3Obstruction.TwinHeat
import Deprecated.Connes.Phase3Obstruction.TwinMain
import Deprecated.Connes.Phase3Obstruction.Mass61Budget
import Deprecated.Connes.Phase3Obstruction.Mass67Budget

/-!
The same independent choice of regularity profiles also strengthens
the four-generator conclusion.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048

theorem twinBaseFit : Twin.Budget 10 Mass67.test Mass61.test (147/1000) (49/100) := by
  constructor
  · constructor <;> norm_num [Mass67.test,Mass67.tuned,Profile.rounding,tiny]
  · constructor <;> norm_num [Mass61.test,Mass61.tuned,Profile.rounding,tiny]
  all_goals norm_num [Mass67.test,Mass67.tuned,Mass61.test,Mass61.tuned,Twin.backSq,
    ShortWalk.moment,Twin.single,Twin.frame,SignWalk.edit,Profile.price,tiny]

theorem rigid91 : Rigidity (tiny 91) := by
  intro d hd B h
  obtain ⟨q,s⟩ := twinBase (r:=61) h (by decide) le_rfl
  obtain ⟨j,k⟩ := base30 (r:=61) (ATCutPad.Four.inputs h) (by decide) le_rfl
  exact Twin.four Mass67.provide Mass61.provide twinBaseFit h q s j.ready k.ready
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass61.test,Mass61.tuned])
    (tiny_anti (by decide))

#print axioms rigid91
end MIPStar.Connes.Phase3Obstruction
