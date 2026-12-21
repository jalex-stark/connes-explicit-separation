import Deprecated.Connes.Phase3Obstruction.CometWarm
import Deprecated.Connes.Phase3Obstruction.MercurySix

/-! Apply the stronger paired channels to the existing Mercury profiles. -/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2048

theorem denial81 : Heat.Denial 81 := by
  intro d hd B h
  obtain ⟨q,s,_⟩ := Comet.twinSix (r:=57) h.toUnsigned.toStrong (by decide) le_rfl
  have g := (ATCutPad.Independent.pad_unsigned h.toUnsigned).toStrong
  obtain ⟨_,k,j⟩ := Comet.twinSix (r:=57) g (by decide) le_rfl
  have w := Comet.warmSix (r:=57) g (by decide) (by decide) le_rfl k.ready
  exact Mercury.impossible Mass62.provide Mass57.provide mercurySixFit h q s j.ready k.ready w
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass57.test,Mass57.tuned]) le_rfl

#print axioms denial81
end MIPStar.Connes.Phase3Obstruction
