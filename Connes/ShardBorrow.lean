module

public import Connes.ShardData
public import Connes.DoubleFirst
public import Connes.ShardEncode

@[expose] public section
/-! SHARD §4. No extra mirror questions. Each single-bit copy
has an ordinary comparison in common with the full report. -/
namespace MIPStar.Connes.Shard.Borrow
open Square
open Duo (Site site number)
open Double (Roles Reps stepTest path_of atSlot code Plan)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def w : Roles := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩
def x (i : J) := site (xs.getD i.val 0)
def y (j : J) := site (ys.getD j.val 0)

theorem lo : ∀ (i : J) (a : I) (j : J),
    stepTest w (i,a) (y j) (across.getD (3*number (i,a)+j.val) (0,0)) = true := by decide +kernel

theorem hi : ∀ (i j : J) (a : I),
    stepTest w (x i) (j,a) (rev.getD (12*i.val+number (j,a)) (0,0)) = true := by decide +kernel

def centers : Reps w where
  x := x
  y := y
  rx := by decide
  cy := by decide
  first u j := path_of (lo u.1 u.2 j)
  last i v := path_of (hi i v.1 v.2)

def p : Plan 40 42 where
  left u := left.getD (code u) none
  right v := right.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Sheet 40 42 where
  p := p
  part u := part.getD (code u) none
  tag u := atSlot (link.getD (code u) 0)
  bit _ := clip (some 0)

theorem left_size : sheet.fits 58 := by decide +kernel
theorem right_size : Double.fits sheet.p.right 58 := by decide +kernel

#print axioms centers
#print axioms left_size
#print axioms right_size
end MIPStar.Connes.Shard.Borrow
