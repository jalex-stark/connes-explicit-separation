import Connes.Phase3Wing.HeddleBundle
import Deprecated.Connes.Phase3Wing.HeddleScore
import Deprecated.Connes.Phase3Wing.TwillBundle

/-! Declarations formerly in `Connes.Phase3Wing.HeddleBundle` that no main theorem uses. -/

/-! Nested squares with a moved-row payload. The outer game may merge
equivalent reports. Routing and the first-row condition suffice for the
finite-dimensional estimate. -/
namespace MIPStar.Connes.Phase3Wing.Heddle.Bundle
open Square Crown Amplify Phase3Gap Phase3Gap.Bundle
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
open Twill (Echo)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

variable {q r a b A B l t n m d k e w i : ℕ} {o : Shape q r a b A B}
  {p : Plan a b l (m+t)} {s : Weft.Layout n l t} {c : Board n m}
  {T : Rect d k} {C : ℝ}

variable [NeZero q] [NeZero r] [NeZero A] [NeZero B]

variable [NeZero a] [NeZero b] [NeZero l] [NeZero (m+t)] {G : Type} [Group G] {j : G}

theorem weak_close {R : Relation l} {S : Relation (m+t)}
    (ok : Compatible (s.board c) R S)
    (left : o.left.SafeAs R p.left) (right : o.right.SafeAs S p.right)
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good (s.board c))
    (h : Routed o p (s.board c) e) (g : s.Valid c) (x : Single p s c)
    (read : Point.Reading c C) (pc : 8 ≤ C)
    (hb : (q:ℝ)*r*(fee e*C)^2 ≤ (2:ℝ)^w) (bad : ¬ Point.Witness (tiny i)) :
    Result (game o p (s.board c)) q r A B (2*i+w) := by
  have hco := weak_perfect o p _ ok hj hc hg left right
  have hq := weak_bound h g x read pc hb bad
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra z
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid z).symm.trans hco)

#print axioms weak_close
end
end MIPStar.Connes.Phase3Wing.Heddle.Bundle
