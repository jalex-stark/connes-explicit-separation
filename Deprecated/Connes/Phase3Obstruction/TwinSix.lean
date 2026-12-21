import Deprecated.Connes.Phase3Obstruction.TwinHeat
import Deprecated.Connes.Phase3Obstruction.TwinMain
import Deprecated.Connes.Phase3Obstruction.Mass58Budget

/-!
Use the existing tolerance at exponent 64 for the five lamps
and the new exponent 58 profile on the full tuple.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048

theorem twinFit : Twin.Budget 8 ATCutMassFit.Four.test Mass58.test (41/100) (7/5) := by
  constructor
  · exact ATCutMassFit.Four.good.toAdmissible
  · constructor <;> norm_num [Mass58.test,Mass58.tuned,Profile.rounding,tiny]
  all_goals norm_num [ATCutMassFit.Four.test,ATCutMassFit.Four.tuned,Mass58.test,Mass58.tuned,
    Twin.backSq,ShortWalk.moment,Twin.single,Twin.frame,SignWalk.edit,Profile.price,tiny]

theorem denial88 : Heat.Denial 88 := by
  intro d hd B h
  obtain ⟨q,s⟩ := twinSix (r:=58) h.toUnsigned.toStrong (by decide) le_rfl
  obtain ⟨j,k⟩ := six30 (r:=58)
    (ATCutPad.Independent.pad_unsigned h.toUnsigned).toStrong (by decide) le_rfl
  exact Twin.impossible ATCutMassFit.providesFour Mass58.provide twinFit h q s j.ready k.ready
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass58.test,Mass58.tuned]) le_rfl

#print axioms denial88
end MIPStar.Connes.Phase3Obstruction
