import Connes.Phase3Wing.NestGame

/-! Two independent magic squares choose the payload questions. The coding
on the left forgets a payload letter only at an unoccupied slot. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Phase3Gap BlockWing Crown Amplify
open Mux (adapt adapt_corr)
open Win (sign colsign)
open Tradeoff.SingleRect (pullStrat source_small_ok)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

attribute [local irreducible] Nine.outer in
theorem perfect_strat {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    (solved : Sync.Solved Twine.Frame.table) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (S : CoStrategy I I ReplyA ReplyB E),
      ∀ x y a b, outer.check (inner.check payload) x y a b = false → S.corr x y a b = 0 := by
  obtain ⟨G', _, l, z, u, t, i, r, j', d⟩ := solved
  obtain ⟨Z⟩ := Pack.source Span.honest Twine.Pins.valid t i r j' d
  let R := Nine.outer j hj
  let A := pullStrat R outer.r outer.c
  let B := pullStrat R inner.r inner.c
  let C := pullStrat Z.small (fun u => (left u).getD 0) (fun v => (right v).getD 0)
  refine ⟨_, _, _, _, adapt A (adapt B C), ?_⟩
  rintro x y ⟨a,i,u⟩ ⟨b,l,v⟩ bad
  rw [adapt_corr,adapt_corr]
  change R.corr (outer.r x) (outer.c y) a b *
    (R.corr (inner.r (x,a)) (inner.c (y,b)) i l *
    Z.small.corr ((left ((x,a),i)).getD 0) ((right ((y,b),l)).getD 0) u v) = 0
  by_cases e : sign a (outer.c y) = colsign b (outer.c y) (outer.r x)
  · by_cases f : sign i (inner.c (y,b)) = colsign l (inner.c (y,b)) (inner.r (x,a))
    · simp only [Grid.check,Double.bitA,Double.bitB,e,f,decide_true,Bool.true_and,payload] at bad
      cases tl : left ((x,a),i) <;> cases tr : right ((y,b),l) <;> simp only [tl,tr] at bad
      · contradiction
      · contradiction
      · contradiction
      · rw [Option.getD_some,Option.getD_some,source_small_ok Z Span.paired _ _ _ _ bad,
          mul_zero,mul_zero]
    · have l0 := Nine.outer_ok hj hc (inner.r (x,a)) (inner.c (y,b)) i l f
      change R.corr _ _ _ _ = 0 at l0
      rw [l0,zero_mul,mul_zero]
  · have l0 := Nine.outer_ok hj hc (outer.r x) (outer.c y) a b e
    change R.corr _ _ _ _ = 0 at l0
    rw [l0,zero_mul]

theorem co : game.coValue = 1 := by
  change game.toGame.coValue = 1
  obtain ⟨G, _, ⟨t⟩⟩ := Twine.solution
  have hsol : Sync.Solved Twine.Frame.table :=
    ⟨G, _, _, _, _, t.base.nontrivial, t.base.involution, t.base.central,
      Twine.Frame.magic t, Twine.Frame.fits t⟩
  obtain ⟨E, _, _, _, S, hS⟩ := perfect_strat t.base.nontrivial t.base.central hsol
  apply Nine.regroup S (send left fits_left) (fun _ => bobEquiv) _ positive.ne'
  intro x y u v bad
  apply hS x y u v
  change (table (fun _ _ => 1) test).toGame.V x y
    (send left fits_left x u) (bobEquiv v) = false at bad
  rw [table_accept,faithful] at bad
  exact bad

#print axioms perfect_strat
#print axioms co
end MIPStar.Connes.Phase3Wing.Nest
