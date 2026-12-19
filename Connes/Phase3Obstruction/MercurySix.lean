import Connes.Phase3Obstruction.MercuryMain
import Connes.Phase3Obstruction.Mass57Budget
import Connes.Phase3Obstruction.Mass62Budget

/-! Verify the two input profiles for MercuryMain. -/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2048

theorem mercurySixFit : Mercury.Budget 8 15 Mass62.test Mass57.test (415/1000) (7/5) := by
  constructor
  · constructor <;> norm_num [Mass62.test,Mass62.tuned,Profile.rounding,tiny]
  · constructor <;> norm_num [Mass57.test,Mass57.tuned,Profile.rounding,tiny]
  all_goals norm_num [Mass62.test,Mass62.tuned,Mass57.test,Mass57.tuned,Mercury.backSq,
    Mercury.moment,Mercury.single,Mercury.frame,Mercury.edit,Profile.price,tiny]

theorem denial82 : Heat.Denial 82 := by
  intro d hd B h
  obtain ⟨q,s,_⟩ := Scale.twinSix (r:=57) h.toUnsigned.toStrong (by decide) le_rfl
  have g := (ATCutPad.Independent.pad_unsigned h.toUnsigned).toStrong
  obtain ⟨_,k,j⟩ := Scale.twinSix (r:=57) g (by decide) le_rfl
  have w := Mercury.warmSix (r:=57) g (by decide) (by decide) le_rfl k.ready
  exact Mercury.impossible Mass62.provide Mass57.provide mercurySixFit h q s j.ready k.ready w
    (by norm_num [tiny]) (by norm_num [tiny,ShortWalk.power,Mass57.test,Mass57.tuned]) le_rfl

#print axioms denial82
end MIPStar.Connes.Phase3Obstruction
