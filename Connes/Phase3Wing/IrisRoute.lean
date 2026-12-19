import Connes.Phase3Wing.IrisRouteData
import Connes.Phase3Wing.Iris
import Connes.Phase3Wing.HeddleRect

/-! A single-square routing with 13 and 15 questions and 16 and 8 answers.
The calibrated vector source allows the two exceptional signs. -/
namespace MIPStar.Connes.Phase3Wing.IrisRoute
open Square Crown Amplify Tradeoff.SingleRect
open Win (sign colsign)
open Mux (adapt adapt_corr)
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

section
variable {QA QB h w : ℕ} [NeZero QA] [NeZero QB] [NeZero h] [NeZero w]
    (p : Plan QA QB h w) (s : Pack.Layout h w)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local irreducible] Nine.outer in
theorem source_value {G : Type} [Group G] {j : G} (hj : j ≠ 1)
    (hc : ∀ g : G, j*g = g*j) (Z : Pack.Source s H) (gp : Pack.paired s = true) :
    (p.cgame s).coValue = 1 := by
  change (p.cgame s).toGame.coValue = 1
  have hpos : 0 < (p.cgame s).toGame.total := by
    rw [p.cgame_total,p.played_total]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos QA)) (Nat.cast_pos.mpr (NeZero.pos QB))
  let R := Nine.outer j hj
  let P := pullStrat Z.small (fun u => (p.left u).getD 0) (fun v => (p.right v).getD 0)
  let S := adapt (pullStrat R p.rA p.cB) P
  apply Nine.regroup S (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv) _ hpos.ne'
  rintro x y ⟨a,u⟩ ⟨b,v⟩ bad
  change (table (fun _ _ => 1) (p.predicate s)).toGame.V x y
    (finProdFinEquiv (a,u)) (finProdFinEquiv (b,v)) = false at bad
  rw [table_accept] at bad
  have bad : p.check s x y (a,u) (b,v) = false := by simpa [Plan.predicate] using bad
  unfold S
  rw [adapt_corr]
  change R.corr (p.rA x) (p.cB y) a b *
    Z.small.corr ((p.left (x,a)).getD 0) ((p.right (y,b)).getD 0) u v = 0
  by_cases e : sign a (p.cB y) = colsign b (p.cB y) (p.rA x)
  · simp only [Plan.check,e,decide_true,Bool.true_and,Plan.board] at bad
    cases tl : p.left (x,a) <;> cases tr : p.right (y,b) <;> simp only [tl,tr] at bad
    · contradiction
    · contradiction
    · contradiction
    · rw [Option.getD_some,Option.getD_some,source_small_ok Z gp _ _ _ _ bad,mul_zero]
  · have zero := Nine.outer_ok hj hc (p.rA x) (p.cB y) a b e
    change R.corr _ _ _ _ = 0 at zero
    rw [zero,zero_mul]
end

theorem commuting : game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := Twine.solution
  obtain ⟨L⟩ := Iris.source t.base.nontrivial t.base.involution t.base.central
    (Twine.Frame.magic t) (Harp.fits t.base.involution t.base.central (Twine.Frame.fits t))
  exact source_value plan Iris.scheme t.base.nontrivial t.base.central L Iris.paired

theorem point_of {r : ℕ} (deny : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result game 13 15 (2*r+105) := by
  have u : Heddle.Rectangular.Reads Iris.scheme 4291000000000 := by
    intro d k i T X Q δ ev n ht price
    exact Iris.recoverPoint ev n ht price
  have q := Heddle.Rectangular.bound (p:=plan) (s:=Iris.scheme) (b:=105)
    layout u (by norm_num) (by norm_num) deny
  refine ⟨?_,rfl,rfl,rfl,rfl,plan.cgame_count Iris.scheme,commuting,q,
    q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans commuting)

#print axioms source_value
#print axioms commuting
#print axioms point_of
end
end MIPStar.Connes.Phase3Wing.IrisRoute
