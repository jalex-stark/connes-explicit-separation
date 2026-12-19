import Connes.Phase3Wing.NestLayout

/-! A two-layer game with four questions per player. The two coordinates
of each slot are read from the outer and inner square answers. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Phase3Gap BlockWing.Span Crown Amplify Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

def payload : Test Slot Slot I K := fun u v a b =>
  match left u, right v with
  | some i, some j => (Pack.sheet scheme).test i j a b
  | _, _ => true

def test : Test I I (Fin 55) (Fin 32) := fun i j a b =>
  outer.check (inner.check payload) i j (recv left 55 i a) (bobEquiv.symm b)

def game : CGame := table (fun _ _ => 1) test

theorem unit_weights (i j : I) : game.toGame.w i j = 1 := by
  change ((table (fun _ _ => 1) test).weight i j : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem total : game.toGame.total = 16 := by
  change (∑ i : I, ∑ j : I, game.toGame.w i j) = _
  simp only [unit_weights]
  norm_num [I]

theorem weights : game.weights.length = 16 := table_size _ _

theorem positive : 0 < game.toGame.total := by
  rw [total]
  norm_num

theorem spec (i j : I) (a : Fin 55) (b : Fin 32) :
    game.toGame.V i j a b =
      outer.check (inner.check payload) i j (recv left 55 i a) (bobEquiv.symm b) :=
  table_accept _ _ _ _ _ _

theorem faithful (i j : I) (u : ReplyA) (v : ReplyB) :
    test i j (send left fits_left i u) (bobEquiv v) =
    outer.check (inner.check payload) i j u v := by
  rcases u with ⟨a,b,t⟩
  rw [test,visible,Equiv.symm_apply_apply]
  cases e : left ((i,a),b) <;> simp [Grid.check,payload,digit,e]

#print axioms unit_weights
#print axioms weights
#print axioms faithful
end MIPStar.Connes.Phase3Wing.Nest
