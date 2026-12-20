import Connes.GapFormal.FeedMass

/-! sec:packed. The board realizes the old question law exactly. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxRecDepth 2048
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] [Fintype F]
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- The padded seed produces the actual one-slot question law (sec:packed). -/
lemma draw (v : Prompt F → Prompt F → ℝ) :
    avg (First.Slot.game r e c d) v =
      (U (Vault F)).E (fun s => v ((one d false).ask s) ((one d true).ask s)) := by
  rw [First.Slot.draw,← Wire.uniform_equiv (reorder F).symm]
  conv_rhs => rw [Wire.uniform_prod]
  simp only [actual_ask,seed,Equiv.apply_symm_apply,Draw.const]

/-- The two repeated samplers produce the full intermediate distribution (sec:packed). -/
lemma prior : StagePlay.Law (plan d false) (plan d true) (intermediate r e c d) :=
  generated _ _ _ (draw r e c d)

/-- The intermediate game's total question weight is nonzero (sec:packed). -/
lemma nonzero : (intermediate r e c d).total ≠ 0 := by
  rw [intermediate,Game.total_pow,First.Slot.total,one_pow]
  exact one_ne_zero

#print axioms draw
#print axioms prior
#print axioms nonzero
end MIPStar.GapFormal.ScalePrice.Feed
