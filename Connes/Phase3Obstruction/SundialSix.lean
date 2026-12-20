import Connes.Phase3Obstruction.SundialReady

/-! Use the same two algebra budgets as BirchSix. Reconstruct
the controls for the return from the new channels. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown AltPort Weighted Heat Terminal ATCutPad
open Birch (append recover append_pad wide fits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

theorem impossible {d : ℕ} [NeZero d] {B : Six d} (h : B.Inputs (9/2*tiny 77) (tiny 15))
    (v : Refined B (tiny 77)) : False := by
  obtain ⟨q,s,_⟩ := ready v le_rfl
  obtain ⟨A,u⟩ := Mass65.provide B.H q
  obtain ⟨D,f⟩ := Mass57.provide (append B.G) s
  rw [append_pad,← Independent.pad_G] at f
  rw [← Independent.pad_H] at u
  have e := recover _ (by norm_num [Mass57.test]) f
  have g := v.pad
  obtain ⟨j,k,b⟩ := ready g le_rfl
  have warm := b (restore k)
  have l := Independent.pad_unsigned h.toUnsigned
  have w := LowWalk.six l.toStrong (by norm_num [tiny] : 128*(9/2*tiny 77) ≤ tiny 56) (relax j) (restore k)
  have hs : tiny 56 ≤ tiny (8+ShortWalk.power 8)*(wide Mass57.test).energy := by
    norm_num [tiny,ShortWalk.power,wide,Mass57.test,Mass57.tuned]
  have t : Near (7/5) (Independent.padded B).g (Independent.padded B).l :=
    Mercury.marked fits hs w.nonneg w warm u e (Independent.padded B).z (SixReturn.central l) le_rfl 3 6
  rw [(Independent.pad_mark B).1,(Independent.pad_mark B).2] at t
  exact Orbit.far h.bad le_rfl (unpad_six t)

#print axioms impossible
end MIPStar.Connes.Phase3Obstruction.Sundial
