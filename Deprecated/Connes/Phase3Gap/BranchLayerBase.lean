import Deprecated.Connes.Phase3Gap.BranchCodec
import Connes.Phase3Gap.BundleSound
import Connes.Phase3Gap.PointForce

/-! The extraction argument uses the routes and is independent of
which representatives encode the perfect strategy. -/
namespace MIPStar.Connes.Phase3Gap.Bundle
open Square Crown Amplify
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {q r a b l t n m d k e w z i : ℕ} {o : Shape q r a b l t}
  {p : Plan a b n m} {c : Weft.Play n m} {T : Rect d k}

structure Routed (o : Shape q r a b l t) (p : Plan a b n m) (c : Weft.Play n m)
    (e : ℕ) : Prop where
  layout : p.Valid c
  paths : (grid p c layout).Covers ((grid p c layout).indirect o.reach)
  center : (∀ x y, o.reach (p.repA x) (p.repB y)) ∨ 2 ≤ e
  checks : ∀ x y, y ∈ c.choices x → covers p o.reach x y

variable [NeZero q] [NeZero r]

end
end MIPStar.Connes.Phase3Gap.Bundle
