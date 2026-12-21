import Connes.Phase3Gap.BaySlim
import Deprecated.Connes.Phase3Gap.PointSlim

/-! Declarations formerly in `Connes.Phase3Gap.BaySlim` that no main theorem uses. -/

/-! Use one outer square with three-or-four-answer payloads on different
slots. The unused representatives need only respect the two equivalences. -/
namespace MIPStar.Connes.Phase3Gap.Slim
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {q r l t n m w i z : ℕ} (o : Shape q r l t) (p : Plan q r n m) (c : Weft.Play n m)

open Bundle (Relation Compatible)

variable {R : Relation n} {S : Relation m}

variable {o p c} [NeZero q] [NeZero r]

variable [NeZero l] [NeZero t]

theorem weak_close (ok : Compatible c R S) [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (v : p.Valid c) (a : o.left.SafeAs R p.left) (b : o.right.SafeAs S p.right)
    (f : Point.Forces c z) (g : ¬ Point.Witness (tiny i)) :
    Bundle.Result (game o p c) q r l t (point_loss i z w) := by
  have hco := weak_perfect o p c ok hj hc hg a b
  have hq := point_bound (o:=o) hw v f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms weak_close
end MIPStar.Connes.Phase3Gap.Slim
