import Connes.Phase3Wing.TwillBundle
import Deprecated.Connes.Phase3Gap.BranchLayer

/-! Declarations formerly in `Connes.Phase3Wing.TwillBundle` that no main theorem uses. -/

/-! Stronger extraction needs only the routing data. The two closing
theorems use either safe encodings or equivalence classes of replies. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Bundle
open Square Crown Amplify Phase3Gap Phase3Gap.Bundle
open Tradeoff.Single (Reply Plan)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

variable {q r a b l t n m d k e w z i : ℕ} {o : Shape q r a b l t}
  {p : Plan a b n m} {c : Weft.Play n m} {T : Rect d k}

variable [NeZero q] [NeZero r]

theorem point_bound [NeZero l] [NeZero t] (hw : q*r ≤ 2^w) (h : Valid o p c e)
    (f : Point.Forces c z) (g : ¬ Point.Witness (tiny i)) :
    (game o p c).qValue ≤ 1 - tiny (point_bits i z e w) :=
  weak_bound hw (e:=e) ⟨h.layout,h.paths,h.center,h.checks⟩ f g

theorem point_close [NeZero l] [NeZero t] [NeZero a] [NeZero b] [NeZero n] [NeZero m] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (hw : q*r ≤ 2^w) (h : Valid o p c e) (f : Point.Forces c z)
    (g : ¬ Point.Witness (tiny i)) :
    Result (game o p c) q r l t (point_bits i z e w) := by
  have hco := perfect o p c hj hc hg h.left h.right
  have hq := point_bound hw h f g
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms point_close
end
end MIPStar.Connes.Phase3Wing.Twill.Bundle
