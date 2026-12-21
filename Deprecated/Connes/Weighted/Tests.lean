import Connes.Weighted.Tests
import Deprecated.Connes.Weighted.Endpoints
import Deprecated.Connes.FiveSharp.WeightedPowers

/-! Declarations formerly in `Connes.Weighted.Tests` that no main theorem uses. -/

/-! A finite list of weighted unitaries. Every condition used during
the heat estimates, and every relation used after rounding, is on
this list. -/

namespace MIPStar.Connes.Weighted

open Crown Crown.Grid ConnesSeven AltPort FiveSharp

noncomputable section

variable {d : ℕ}

theorem slot_card : Fintype.card Slot ≤ 2^25 := by
  simp only [Slot, ShiftSlot, RootSOS.Witness.Site, RootSOS.Witness.Idx, F,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  norm_num

#print axioms slot_card

end
end MIPStar.Connes.Weighted
