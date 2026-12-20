import Connes.GapFormal.WiringOffer

/-! costpacked.tex. Complete per-slot legal data layout, before the extra spin. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (i : Side)
    {v : X → Vault F} {y : X → Answer F}

/-- Local vault and answer supplied to the data circuit (sec:packed). -/
abbrev Data (F : Type) := Vault F × Answer F

/-- Computed fields, bits, controls and the two local observations. The proof retains 1,053 cells
of slack within the 60,347-cell allowance (sec:packed). -/
theorem available (q : Fintype.card F = 2^18) :
    ∃ l : Input F (Data F) 59294, l.Full ∧ Observations r e c i l.bank := by
  obtain ⟨b,h,k,t,w⟩ := (build r e c i q).run (data e).legal
  have p : b.count ≤ 59294 :=
    k.trans ((Nat.add_le_add_right (data e).count _).trans (by decide))
  have f : View (data e).bank id := data_full e
  exact ⟨⟨b,h,p⟩,f.mono t,w⟩

/-- Realize a full input exposing the observations within 60,347 cells (sec:packed). -/
theorem data_input (q : Fintype.card F = 2^18) :
    ∃ l : Input F (Data F) 60347, l.Full ∧ Observations r e c i l.bank := by
  obtain ⟨l,h,k⟩ := available r e c i q
  exact ⟨⟨l.bank,l.legal,l.count.trans (by decide)⟩,h,k⟩

#print axioms available
#print axioms data_input
end MIPStar.GapFormal.ScalePrice.Wiring
