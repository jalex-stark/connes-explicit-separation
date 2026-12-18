import scratch.connes.DuoTable
import scratch.connes.DuoStrategy
import scratch.connes.DuoSound
import scratch.connes.NineCollect
import scratch.connes.Binary.Main
import LeanMipstar.Game.Valid

/-! DUO §7. A complete grid gives a valid explicit game at the
least possible question counts for a perfect commuting separation. -/
namespace MIPStar.Connes.Duo
open Square Crown
variable {n m r b l t : ℕ} {c : Board n m} {w : Grid n m} {C : ℝ}

theorem co (a : w.a.Fits l) (y : w.b.Fits t)
    {G : Type} [Group G] {j : G} {z : Fin m → Square.K → G} {v : Fin n → I → G}
    (hj : j ≠ 1) (hj₂ : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (m0 : ∀ y t, c.col y = some t → ∀ p, z y p = 1) (f : c.Fits j z v) :
    (game w c l t).coValue = 1 := by
  change (game w c l t).toGame.coValue = 1
  rw [← (labels w c l t).co_eq]
  obtain ⟨E,_,_,_,S,hS⟩ := existence w hj hj₂ hc m0 f
  apply Nine.regroup S (w.a.send a) (w.b.send y) _ (by rw [total]; norm_num)
  intro x j u v bad
  apply hS
  rwa [← unchanged c a y x j u v]

theorem finite [NeZero l] [NeZero t] (a : Routing w c)
    (hc : CanRead c C) (hb : C ≤ 2^b) (h : ¬ Witness (tiny r)) :
    (game w c l t).qValue ≤ 1 - tiny (bits r b) := by
  change (game w c l t).toGame.qValue ≤ _
  rw [← (labels w c l t).q_eq]
  exact sound a _ _ hc hb h

def Result (A : CGame) (x y p : ℕ) : Prop :=
  A.IsValid ∧ A.nX = 3 ∧ A.nY = 3 ∧ A.nA = x ∧ A.nB = y ∧
  A.weights.length = 9 ∧ A.coValue = 1 ∧ A.qValue ≤ 1 - (1/2:ℝ)^p ∧ A.qValue < 1 ∧
  ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → A.nX ≤ D.nX ∧ A.nY ≤ D.nY

theorem result (h : (game w c l t).coValue = 1)
    (q : (game w c l t).qValue ≤ 1 - tiny r) : Result (game w c l t) l t r := by
  refine ⟨?_,rfl,rfl,rfl,rfl,count w c l t,h,q,q.trans_lt (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans h)
  · intro D hd p
    obtain ⟨x,y,_⟩ := Binary.necessary D hd p
    exact ⟨x,y⟩

#print axioms co
#print axioms finite
#print axioms result
end MIPStar.Connes.Duo
