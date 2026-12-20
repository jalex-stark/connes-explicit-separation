import Connes.GapFormal.FeedFront

/-! costpacked.tex. Gap and mirrors before encoding, with the instantiated sampler. -/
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
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


set_option maxRecDepth 2048
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

namespace Front

/-- Even before the exceptions, a synchronous strategy produces every comparison (sec:packed). -/
theorem honest : Mirrors w.complete.V :=
  Second.perfect w.h w.G w.p (plan w.d false) (plan w.d true)
    (w.read false) (w.read true) (intermediate w.r w.e w.c w.d)
    (pieces w.d false) (pieces w.d true) (reads w.r w.e w.c w.d)
    (joint_mirrors w.r w.e w.c w.d w.G.q)

/-- A finite value bound on the actual checks, including the budget exceptions (sec:packed). -/
theorem finite : w.packed.qValue ≤ 1-975/1000 :=
  Second.gap w.h w.G w.p (plan w.d false) (plan w.d true)
    (w.read false) (w.read true) (intermediate w.r w.e w.c w.d)
    (prior w.r w.e w.c w.d) (reads w.r w.e w.c w.d)
    (nonzero w.r w.e w.c w.d) (repeated w.r w.e w.c w.d w.G.q).2.le

end Front
#print axioms Front.honest
#print axioms Front.finite
end MIPStar.GapFormal.ScalePrice.Feed
