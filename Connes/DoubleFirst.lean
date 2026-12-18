module

public import Connes.DoubleData
public import Connes.DoublePaths
public import Connes.Weft.Equal

@[expose] public section
/-! DOUBLE §4. The path and placement certificates. These finite
checks use the Lean board, including its exact support lists. -/
namespace MIPStar.Connes.Double
open Square
open Duo (Site site number symbol)

def atSlot (i : ℕ) : Slot := (site (i/4),symbol i)
def code (u : Slot) : ℕ := 4*number u.1 + u.2.val

def stepTest (w : Roles) (u v : Site) (z : ℕ × ℕ) :=
  let a := site z.1
  let b := site z.2
  decide (w.row a = w.row u ∧ w.col b = w.col v ∧ Duo.edge u b ∧ Duo.edge a b ∧ Duo.edge a v)

theorem path_of {w : Roles} {u v : Site} {z : ℕ × ℕ} (h : stepTest w u v z = true) : path w u v :=
  ⟨site z.1,site z.2,of_decide_eq_true h⟩

theorem valid_of {n m : ℕ} {w : Roles} {p : Plan n m} {c : Weft.Play n m}
    (x : ∀ i, p.left (p.x i) = some i) (y : ∀ j, p.right (p.y j) = some (.inl j))
    (h : ∀ i, (c.choices i).all (fun j => decide (p.covered w i j)) = true) :
    p.Valid w c :=
  ⟨x,y,fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (h i)) j hj)⟩

namespace First

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def w : Roles := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩
def x (i : J) := site ([0,6,4].getD i.val 0)
def y (j : J) := site ([3,1,2].getD j.val 0)

theorem lo : ∀ (i : J) (a : I) (j : J),
    stepTest w (i,a) (y j) (across.getD (3*number (i,a)+j.val) (0,0)) = true := by decide +kernel

theorem hi : ∀ (i j : J) (a : I),
    stepTest w (x i) (j,a) (reverse.getD (12*i.val+number (j,a)) (0,0)) = true := by decide +kernel

def centers : Reps w where
  x := x
  y := y
  rx := by decide
  cy := by decide
  first u j := path_of (lo u.1 u.2 j)
  last i v := path_of (hi i v.1 v.2)

def p : Plan 41 41 where
  left u := left.getD (code u) none
  right v := right.getD (code v) none
  x i := atSlot (main.getD i.val 0)
  y j := atSlot (target.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else main.getD i.val 0)
  mirror _ := atSlot mirror

theorem layout : p.Valid w Weft.Equal.board :=
  valid_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms centers
#print axioms layout
end First
end MIPStar.Connes.Double
