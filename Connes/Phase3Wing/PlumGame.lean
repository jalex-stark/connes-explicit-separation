import Connes.Phase3Wing.PlumLayout

/-! The two activations with a common key at position 45 have just
three distinct reports. The second activation has no secondary tag.
Both players now encode each empty slot with a single letter. -/
namespace MIPStar.Connes.Phase3Wing.PlumGrid
open Square Phase3Gap Plum Crown Amplify Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem redundancy : (Pack.pairs scheme).all (fun q =>
    decide (q.x ≠ 45 ∨ ∀ b, q.accept 2 b = q.accept 3 b)) = true := by decide

theorem contract_ok (x : Fin 49) (y : Fin 60) (a : I) (b : K) :
    (Pack.sheet scheme).test x y (contract x a) b =
      (Pack.sheet scheme).test x y a b := by
  unfold contract
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    apply Bool.eq_iff_iff.mpr
    simp only [Pack.sheet,Rule.spec,List.all_eq_true]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    have k := of_decide_eq_true (List.all_eq_true.mp redundancy q hq)
    by_cases e : q.x = 45
    · rw [k.resolve_left (not_not_intro e) b]
    · simp only [e,false_and,if_false]
  next => rfl

def payload : Test Slot Slot I K := fun u v a b =>
  match left u,right v with
  | some i,some j => (Pack.sheet scheme).test i j a b
  | _,_ => true

def test : Test I I (Fin 54) (Fin 31) := fun i j a b =>
  outer.check (inner.check payload) i j (recv (alice left) 54 i a) (recv (bob right) 31 j b)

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

theorem spec (i j : I) (a : Fin 54) (b : Fin 31) :
    game.toGame.V i j a b =
      outer.check (inner.check payload) i j (recv (alice left) 54 i a) (recv (bob right) 31 j b) :=
  table_accept _ _ _ _ _ _

theorem faithful (i j : I) (u : ReplyA) (v : ReplyB) :
    test i j (send (alice left) fits_left i u) (send (bob right) fits_right j v) =
    outer.check (inner.check payload) i j u v := by
  rcases u with ⟨a,b,t⟩
  rcases v with ⟨c,d,z⟩
  rw [test,visible,visible]
  cases e : left ((i,a),b) <;> cases f : right ((j,c),d) <;>
    simp [Grid.check,payload,alice,bob,e,f,contract_ok]

#print axioms unit_weights
#print axioms weights
#print axioms contract_ok
#print axioms faithful
end MIPStar.Connes.Phase3Wing.PlumGrid
