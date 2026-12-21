import Deprecated.Connes.Phase3Obstruction.OrientedTwin
import Deprecated.Connes.Phase3Obstruction.TwinSix
import Deprecated.Connes.Phase3Obstruction.TwinFour

/-! Apply the independently tuned profiles to the one-bit stronger heat bound. -/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 2048

theorem denial87 : Heat.Denial 87 := by
  intro d hd B h
  obtain ⟨q,s,_⟩ := Oriented.twinSix (r:=58) h.toUnsigned.toStrong (by decide) le_rfl
  obtain ⟨_,k,j⟩ := Oriented.twinSix (r:=58)
    (ATCutPad.Independent.pad_unsigned h.toUnsigned).toStrong (by decide) le_rfl
  exact Twin.impossible ATCutMassFit.providesFour Mass58.provide twinFit h q s j.ready k.ready
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass58.test,Mass58.tuned]) le_rfl

theorem rigid90 : Rigidity (tiny 90) := by
  intro d hd B h
  obtain ⟨q,s,_⟩ := Oriented.twinBase (r:=61) h (by decide) le_rfl
  obtain ⟨_,k,j⟩ := Oriented.twinBase (r:=61) (ATCutPad.Four.inputs h) (by decide) le_rfl
  exact Twin.four Mass67.provide Mass61.provide twinBaseFit h q s j.ready k.ready
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass61.test,Mass61.tuned])
    (tiny_anti (by decide))

#print axioms denial87
#print axioms rigid90
end MIPStar.Connes.Phase3Obstruction
