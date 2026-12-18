module

public import Connes.DoublePerfect
public import Connes.DoubleSound
public import Connes.DoubleTable
public import Connes.DuoComplete

@[expose] public section
/-! DOUBLE §6. An explicit nine-pair game with certified loss. -/
namespace MIPStar.Connes.Double
open Square Crown
variable {n m r b l t : ℕ} [NeZero n] [NeZero m] [NeZero l] [NeZero t]
    {c : Weft.Play n m} {w : Roles} {p : Plan n m}

omit [NeZero l] [NeZero t] in
theorem co (a : fits p.left l) (y : fits p.right t)
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (h : Good c) :
    (game w p c l t).coValue = 1 := by
  change (game w p c l t).toGame.coValue = 1
  rw [← (labels w p c l t).co_eq]
  obtain ⟨E,_,_,_,S,hS⟩ := full w p hj hc h
  apply Nine.regroup S (send p.left a) (send p.right y) _ (by rw [total]; norm_num)
  intro x j u v bad
  apply hS
  rwa [← unchanged w c a y x j u v]

omit [NeZero n] [NeZero m] in
theorem finite (z : Reps w) (a : p.Valid w c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (game w p c l t).qValue ≤ 1 - tiny (bits r b) := by
  change (game w p c l t).toGame.qValue ≤ _
  rw [← (labels w p c l t).q_eq]
  exact sound z a _ _ f h

omit [NeZero l] [NeZero t] [NeZero n] [NeZero m] in
theorem result (h : (game w p c l t).coValue = 1)
    (q : (game w p c l t).qValue ≤ 1 - tiny r) : Duo.Result (game w p c l t) l t r := by
  refine ⟨?_,rfl,rfl,rfl,rfl,count w p c l t,h,q,q.trans_lt (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans h)
  · intro D hd f
    obtain ⟨x,y,_⟩ := Binary.necessary D hd f
    exact ⟨x,y⟩

#print axioms co
#print axioms finite
#print axioms result
end MIPStar.Connes.Double
