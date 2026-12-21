import Connes.Phase3Small.WeightedResults

/-! Declarations formerly in `Connes.Phase3Small.WeightedResults` that no main theorem uses. -/

/-! The original and compressed games with weighted transport.
The first specialization retains arbitrary Weft and witness bounds. -/
namespace MIPStar.Connes.Phase3Small.Weighted
open Crown
set_option maxRecDepth 16384
set_option maxHeartbeats 350000

variable {r b : ℕ}

theorem paper : Duo.Result Double.First.small 61 58 526 := paper_at (r:=192) Carry.no

#print axioms paper

theorem balanced : Duo.Result Shard.Borrow.small 58 58 526 := balanced_at (r:=192) Carry.no

#print axioms balanced

theorem saber : Duo.Result Shard.SaberCase.small 58 55 576 := saber_at (r:=192) Carry.no

#print axioms saber

theorem trade : Duo.Result Tradeoff.Shard55.small 58 55 576 := trade_at (r:=192) Carry.no

#print axioms trade

theorem half : Duo.Result Half.small 57 55 576 := half_at (r:=192) Carry.no

#print axioms half

theorem foil : Duo.Result Foil.small 57 53 577 := foil_at (r:=192) Carry.no

#print axioms foil

theorem knot : Duo.Result Knot.small 56 56 526 := knot_at (r:=192) Carry.no

#print axioms knot

theorem bend : Duo.Result Bend.small 52 55 576 := bend_at (r:=192) Carry.no

#print axioms bend

theorem cord : Duo.Result Cord.small 54 55 527 := cord_at (r:=192) Carry.no

#print axioms cord

theorem reed : Duo.Result Reed.small 54 53 527 := reed_at (r:=192) Carry.no

#print axioms reed
end MIPStar.Connes.Phase3Small.Weighted
