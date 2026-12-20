import Connes.Phase3Obstruction.BirchReady

/-! Use the enlarged tuple only to obtain the full algebra on the
common extension. The return proof uses Mercury.marked on the original
list of coordinates there, with the appropriately raised energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Crown AltPort Weighted Heat Terminal ATCutPad
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem fits : Mercury.Budget 8 15 Mass65.test (wide Mass57.test) (444/1000) (7/5) := by
  constructor
  · constructor <;> norm_num [Mass65.test,Mass65.tuned,Profile.rounding,tiny]
  · constructor <;> norm_num [wide,Mass57.test,Mass57.tuned,Profile.rounding,tiny]
  all_goals norm_num [wide,Mass65.test,Mass65.tuned,Mass57.test,Mass57.tuned,Mercury.backSq,
    Mercury.moment,Mercury.single,Mercury.frame,Mercury.edit,Profile.price,tiny]

theorem impossible {d : ℕ} [NeZero d] {B : Six d} (h : B.Inputs (9/2*tiny 78) (tiny 15))
    (v : Ray.Regular B (tiny 78)) : False := by
  obtain ⟨q,s,_⟩ := ready v le_rfl
  obtain ⟨A,u⟩ := Mass65.provide B.H q
  obtain ⟨D,f⟩ := Mass57.provide (append B.G) s
  rw [append_pad,← Independent.pad_G] at f
  rw [← Independent.pad_H] at u
  have e := recover _ (by norm_num [Mass57.test]) f
  have g := v.pad
  obtain ⟨_,k,j⟩ := Ember.twinSix (r:=56) g (by decide) le_rfl
  have warm := (ready g le_rfl).2.2 k.ready
  have l := Independent.pad_unsigned h.toUnsigned
  have w := LowWalk.six l.toStrong (by norm_num [tiny] : 128*(9/2*tiny 78) ≤ tiny 56) j.ready k.ready
  have hs : tiny 56 ≤ tiny (8+ShortWalk.power 8)*(wide Mass57.test).energy := by
    norm_num [tiny,ShortWalk.power,wide,Mass57.test,Mass57.tuned]
  have t : Near (7/5) (Independent.padded B).g (Independent.padded B).l :=
    Mercury.marked fits hs w.nonneg w warm u e (Independent.padded B).z (SixReturn.central l) le_rfl 3 6
  rw [(Independent.pad_mark B).1,(Independent.pad_mark B).2] at t
  exact Orbit.far h.bad le_rfl (unpad_six t)

#print axioms fits
#print axioms impossible
end MIPStar.Connes.Phase3Obstruction.Birch
