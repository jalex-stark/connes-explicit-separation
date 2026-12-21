import Connes.Phase3Gap.Bundle

/-! Two layers at arbitrary finite widths. We pay a fourfold amplitude
allowance only when the central comparisons themselves require detours. -/
namespace MIPStar.Connes.Phase3Gap.Bundle
open Square Crown Amplify
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {q r a b l t n m d k e w z i : ℕ} {o : Shape q r a b l t}
  {p : Plan a b n m} {c : Weft.Play n m} {T : Rect d k}

structure Valid (o : Shape q r a b l t) (p : Plan a b n m) (c : Weft.Play n m)
    (e : ℕ) : Prop where
  layout : p.Valid c
  left : o.left.Safe p.left
  right : o.right.Safe p.right
  paths : (grid p c layout).Covers ((grid p c layout).indirect o.reach)
  center : (∀ x y, o.reach (p.repA x) (p.repB y)) ∨ 2 ≤ e
  checks : ∀ x y, y ∈ c.choices x → covers p o.reach x y

variable [NeZero q] [NeZero r]

structure Result (u : CGame) (q r l t i : ℕ) : Prop where
  valid : u.IsValid
  nX : u.nX = q
  nY : u.nY = r
  nA : u.nA = l
  nB : u.nB = t
  weights : u.weights.length = q*r
  co : u.coValue = 1
  finite : u.qValue ≤ 1 - tiny i
  strict : u.qValue < 1

end
end MIPStar.Connes.Phase3Gap.Bundle
