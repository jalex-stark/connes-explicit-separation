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

#print axioms moved_co
#print axioms original_result
#print axioms moved_result
end
end MIPStar.Connes.Phase3Weft
