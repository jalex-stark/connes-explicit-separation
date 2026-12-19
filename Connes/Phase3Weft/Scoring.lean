import Connes.FocusBoard
import Connes.WeftGame
import LeanMipstar.Game.Valid

/-! Four answers per player. The original square boards use the whole
loss of a question pair. The moved boards also have a direct score
from any Weft.Forces theorem, using their finite pair lists. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset
noncomputable section
variable {n m r b w p : ℕ} {c : Board n m} {u : Play n m}
set_option maxHeartbeats 1300000

structure Result (g : CGame) (x y weights p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 4
  nB : g.nB = 4
  weights : g.weights.length = weights
  unitWeights : ∀ e ∈ g.weights, e.2.2 = 1
  co : g.coValue = 1
  q : g.qValue ≤ 1 - (1/2:ℝ)^p
  strict : g.qValue < 1

def Reading (c : Board n m) (b : ℕ) : Prop :=
  ∀ {D K r : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
    2^b*η ≤ tiny r → Witness (tiny r)

theorem original_score (read : Reading c b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : c.game.qValue ≤ 1 - tiny ((r+b+1)*2+w) := by
  rw [← c.spec_game]
  apply c.spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,e⟩ := Dilate.rectangular S
  let a := r+b+1
  apply g
  apply read (η:=2*tiny a) (Y:=T) _ ht
  · rw [← mul_assoc,← pow_succ]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by have := tiny_pos a; positivity,?_⟩
  intro x y u s f mask _ pass
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply restricted _ (tiny_pos a).le _ _ _ pass
  exact Energy.from_table c.spec S.corr_isProb ((c.sampled x y).mpr u)
    hw (sub_le_comm.mp h.le) (e x y)

def spec (u : Play n m) : FiniteSpec n m 4 4 (Fin n) (Fin m) :=
  ⟨Equiv.refl _,Equiv.refl _,u.samples,u.check⟩

theorem spec_game (u : Play n m) : (spec u).game = u.game := by
  unfold FiniteSpec.game
  rw [show (spec u).encode = id from rfl,List.map_id]
  rfl

theorem moved_co (perf : Weft.Perfect u) (hu : 0 < u.samples.length) : u.game.coValue = 1 := by
  obtain ⟨H,_,_,_,S,hS⟩ := perf
  rw [← spec_game]
  exact (spec u).perfect S hu (fun x y _ a b bad => hS x y a b bad)

theorem moved_score (force : Forces u b) (hw : u.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : u.game.qValue ≤ 1 - tiny ((r+b+18)*2+w) := by
  rw [← spec_game]
  apply (spec u).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,e⟩ := Dilate.rectangular S
  let a := r+b+18
  apply g
  apply force (ε:=32*tiny a) (T:=T) _ ht
  · rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by have := tiny_pos a; positivity,?_⟩
  intro x y f i j z
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply to_amplitude (w:=w) (rectHSNorm_nonneg _ _)
  apply (e x y i j).le.trans
  apply ((spec u).event S.corr_isProb ((u.sampled x y).mpr f) z).trans
  exact mul_le_mul (by exact_mod_cast hw) (sub_le_comm.mp h.le)
    (sub_nonneg.mpr ((spec u).played.winProb_le_one S.corr_isProb)) (by positivity)

theorem original_result (mass : c.samples.length = w) (co : c.game.coValue = 1)
    (q : c.game.qValue ≤ 1 - tiny p) : Result c.game n m w p := by
  refine ⟨⟨c.total_pos,by exact Nat.succ_pos _,by exact Nat.succ_pos _⟩,
    rfl,rfl,rfl,rfl,?_,?_,co,q,q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  · simp only [Board.game,List.length_map,mass]
  · intro e h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem moved_result (mass : u.samples.length = w) (pos : 0 < w) (perf : Weft.Perfect u)
    (q : u.game.qValue ≤ 1 - tiny p) : Result u.game n m w p := by
  have hp : 0 < u.samples.length := mass.symm ▸ pos
  have tot : 0 < u.played.total := by rw [u.total]; exact_mod_cast hp
  refine ⟨⟨tot,by exact Nat.succ_pos _,by exact Nat.succ_pos _⟩,rfl,rfl,rfl,rfl,
    ?_,?_,moved_co perf hp,q,q.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  · simp only [Play.game,List.length_map,mass]
  · intro e h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rfl

#print axioms original_score
#print axioms moved_score
#print axioms moved_co
#print axioms original_result
#print axioms moved_result
end
end MIPStar.Connes.Phase3Weft
