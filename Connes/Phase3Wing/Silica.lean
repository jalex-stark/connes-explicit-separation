import Connes.Phase3Wing.SilicaSetup

/-! Purely binary games with every split of the 97 row questions.
The two players' question counts sum to 217. -/
namespace MIPStar.Connes.Phase3Wing.Silica
open Nacre Crown
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
variable {k m r x y b : ℕ}

structure Result (g : CGame) (x y b : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 2
  nB : g.nB = 2
  weights : g.weights.length = x*y
  co : g.coValue = 3059/3222
  finite : g.qValue ≤ 3059/3222 - 13*tiny b/895
  strict : g.qValue < g.coValue

theorem finish {g : CGame}
    (sizes : g.nX = x ∧ g.nY = y ∧ g.nA = 2 ∧ g.nB = 2 ∧ g.weights.length = x*y)
    (values : g.coValue = 3059/3222 ∧ g.qValue ≤ 3059/3222 - 13*tiny b/895) :
    Result g x y b := by
  obtain ⟨f,v,a,u,n⟩ := sizes
  refine ⟨?_,f,v,a,u,n,values.1,values.2,?_⟩
  · by_contra bad
    have c := (CGame.coValue_eq_zero_of_not_isValid bad).symm.trans values.1
    norm_num at c
  · have := tiny_pos b
    rw [values.1]
    exact values.2.trans_lt (sub_lt_self _ (by positivity))

theorem slice_of (p : k+m=97) (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result (slice p) (60+k) (60+m) (2*r+92) := by
  have v := PinBalance.values scheme freeColumn ready free
    (finSumFinEquiv.trans (finCongr p)) active model (Nacre.point_of h).finite
  rw [level,factor] at v
  exact finish (PinBalance.sizes scheme freeColumn (finSumFinEquiv.trans (finCongr p))) v

theorem balanced_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result balanced 108 109 (2*r+92) := slice_of (k:=48) (m:=49) rfl h

theorem thin_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result thin 60 157 (2*r+92) := by
  have v := PinSide.values scheme freeColumn ready free active model
    (Nacre.point_of h).finite
  rw [level,factor] at v
  exact finish (PinSide.sizes scheme freeColumn) v

#print axioms slice_of
#print axioms balanced_of
#print axioms thin_of
end MIPStar.Connes.Phase3Wing.Silica
