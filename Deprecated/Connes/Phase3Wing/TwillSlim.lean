import Deprecated.Connes.Phase3Wing.TwillSlimBase
import Deprecated.Connes.Phase3Gap.Slim
import Deprecated.Connes.Phase3Gap.PointPayload

/-! Declarations formerly in `Connes.Phase3Wing.TwillSlim` that no main theorem uses. -/

/-! Charge the enclosing game directly at the four-generator tolerance. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Slim
open Square Crown Phase3Gap Amplify Phase3Gap.Slim
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r l t n m w i z : ℕ} {o : Shape q r l t} {p : Plan q r n m} {c : Weft.Play n m}
variable [NeZero q] [NeZero r]

variable [NeZero l] [NeZero t]

theorem point_close [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (v : p.Valid c) (a : o.left.Safe p.left) (b : o.right.Safe p.right)
    (f : Point.Forces c z) (g : ¬ Point.Witness (tiny i)) :
    Phase3Gap.Bundle.Result (game o p c) q r l t (point_loss i z w) := by
  have hco := perfect o p c hj hc hg a b
  have hq := point_bound (o:=o) hw v f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

end MIPStar.Connes.Phase3Wing.Twill.Slim
