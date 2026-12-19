import Connes.Phase3Gap.FiveSound
import Connes.Phase3Gap.TightForces
import Connes.Tradeoff.Saber39x40
import Connes.CarryGames

/-! Five questions on either side. Inner coloring and assignment found
by finite search, then checked here by reduction in the kernel. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Tradeoff
open Tradeoff.Single (Plan)
set_option maxHeartbeats 9000000
set_option maxRecDepth 32768

def rAList : List J := [
    0,1,2,0,0,1,1,1,0,2
  ]

def cBList : List J := [
    0,1,2,2,1,1,2,1,2,1
  ]

def leftList : List (Option (Fin 39)) := [
    some 0,some 0,some 4,some 17,some 14,some 23,some 18,some 6,some 37,some 22,
    some 36,some 29,some 1,some 26,some 15,some 34,some 30,some 12,some 8,some 16,
    some 31,some 27,some 35,some 32,some 7,some 19,some 21,some 25,some 38,some 5,
    some 3,some 11,some 2,some 13,some 33,some 24,some 9,some 20,some 10,some 28
  ]

def rightList : List (Option (Fin 40)) := [
    some 1,some 0,some 36,some 32,some 2,some 21,some 8,some 5,some 22,some 19,
    some 9,some 24,some 16,some 17,some 11,some 20,some 28,some 25,some 26,some 27,
    some 15,some 31,some 4,some 37,some 39,some 6,some 12,some 7,some 33,some 34,
    some 14,some 35,some 30,some 3,some 29,some 18,some 10,some 13,some 23,some 38
  ]

def xList : List ℕ := [
    0,12,32,30,2,29,7,24,18,36,
    38,31,17,33,4,14,19,3,6,25,
    37,26,9,5,35,27,13,21,39,11,
    16,20,23,34,15,22,10,8,28
  ]

def yList : List ℕ := [
    1,0,4,33,22,7,25,27,6,10,
    36,14,26,37,30,20,12,13,35,9,
    15,5,8,38,11,17,18,19,16,34,
    32,21,3,28,29,31,2,23,39,24
  ]

def copyList : List ℕ := [
    0,0,0,0,1,1,0,1,1,1,
    0,1,1,0,1,0,0,0,1,0,
    1,0,0,1,1,0,1,1,0,1,
    0,0,1,0,0,1,1,1,1,0
  ]

def place (k : ℕ) : L × I :=
  (⟨k/4%10,Nat.mod_lt _ (by decide)⟩,⟨k%4,Nat.mod_lt _ (by decide)⟩)

def plan : Plan 10 10 39 40 where
  rA x := rAList.getD x.val 0
  cB y := cBList.getD y.val 0
  repA := rep
  repB := rep
  left u := leftList.getD (4*u.1.val+u.2.val) none
  right u := rightList.getD (4*u.1.val+u.2.val) none
  x i := place (xList.getD i.val 0)
  y j := place (yList.getD j.val 0)
  pass i j := place (if i.val = 0 then copyList.getD j.val 0 else xList.getD i.val 0)
  tag0 _ := 0
  tag1 _ := 1

theorem layout : plan.Valid Saber39x40.board :=
  plan.validate Saber39x40.board
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem routed : ∀ i j, j ∈ Saber39x40.board.choices i → covers plan reach i j := by
  have e : ∀ i, (Saber39x40.board.choices i).all
      (fun j => decide (covers plan reach i j)) = true := by decide +kernel
  intro i j hj
  exact of_decide_eq_true (List.all_eq_true.mp (e i) j hj)

def small : CGame := game (plan.check Saber39x40.board)

theorem unit_weights (x y : Q) : small.toGame.w x y = 1 := uniform _ _ _

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) : Result small (2*r+193) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  rw [show 2*r+193 = bits r 56 by unfold bits budget; omega]
  exact close v.base.nontrivial v.base.central hg layout rfl rfl routed
    (Tight.saber Saber39x40.valid) h

theorem closed : Result small 577 := at_threshold (r:=192) Carry.no

#print axioms layout
#print axioms routed
#print axioms unit_weights
#print axioms at_threshold
#print axioms closed
end MIPStar.Connes.Phase3Gap.Five
