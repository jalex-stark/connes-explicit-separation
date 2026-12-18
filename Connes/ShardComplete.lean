module

public import Connes.ShardSound
public import Connes.ShardTable
public import Connes.DoubleComplete

@[expose] public section
/-! SHARD §3. Matching exact and finite values for the compressed game. -/
namespace MIPStar.Connes.Shard
open Square Crown
open Double (Roles Good Reps bits total)
variable {n m r b l t : ℕ} [NeZero n] [NeZero m] [NeZero l] [NeZero t]
    {c : Weft.Play n m} {w : Roles} {s : Sheet n m}

omit [NeZero l] [NeZero t] in
theorem co (a : s.fits l) (y : Double.fits s.p.right t)
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (h : Good c) :
    (game w s c l t).coValue = 1 := by
  change (game w s c l t).toGame.coValue = 1
  rw [← (labels w s c l t).co_eq]
  obtain ⟨E,_,_,_,S,hS⟩ := Double.full w s.p hj hc h
  apply Nine.regroup S (s.send a) (Double.send s.p.right y) _ (by rw [total]; norm_num)
  intro x j u v bad
  exact hS x j u v (preserves w c a y x j u v bad)

omit [NeZero n] [NeZero m] in
theorem finite (z : Reps w) (a : s.Valid w c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (game w s c l t).qValue ≤ 1 - tiny (bits r b) := by
  change (game w s c l t).toGame.qValue ≤ _
  rw [← (labels w s c l t).q_eq]
  exact sound z a _ _ f h

omit [NeZero l] [NeZero t] [NeZero n] [NeZero m] in
theorem result (h : (game w s c l t).coValue = 1)
    (q : (game w s c l t).qValue ≤ 1 - tiny r) : Duo.Result (game w s c l t) l t r := by
  refine ⟨?_,rfl,rfl,rfl,rfl,count w s c l t,h,q,q.trans_lt (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans h)
  · intro D hd f
    obtain ⟨x,y,_⟩ := Binary.necessary D hd f
    exact ⟨x,y⟩

#print axioms co
#print axioms finite
#print axioms result
end MIPStar.Connes.Shard
