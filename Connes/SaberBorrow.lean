import Connes.SaberTiles
import Connes.SaberBoard
import Connes.DoubleFirst
import Connes.ShardEncode

/-! SPOOL §3. No extra mirror questions. Each single-bit copy
has an ordinary comparison in common with the full report. -/
namespace MIPStar.Connes.Shard.SaberCase
open Square
open Duo (Site site number)
open Double (Roles Reps stepTest path_of atSlot code Plan)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def w : Roles := ⟨fun u => rows.getD (number u) 0,fun v => cols.getD (number v) 0⟩

def p : Plan 40 39 where
  left u := left.getD (code u) none
  right v := right.getD (code v) none
  x i := atSlot (first.getD i.val 0)
  y j := atSlot (last.getD j.val 0)
  pass i j := atSlot (if i = 0 then copies.getD j.val 0 else first.getD i.val 0)
  mirror _ := atSlot 0

def sheet : Sheet 40 39 where
  p := p
  part u := part.getD (code u) none
  tag u := atSlot (link.getD (code u) 0)
  bit u j := if part.getD (code u) none = some 1 then
    (if Win.sign j 0 then 0 else 1)
    else clip (some 0) j

theorem layout : sheet.Valid w Saber.Balance.board :=
  sheet.validate w Saber.Balance.board (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem left_size : sheet.fits 58 := by decide +kernel
theorem right_size : Double.fits sheet.p.right 55 := by decide +kernel

#print axioms layout
#print axioms left_size
#print axioms right_size
end MIPStar.Connes.Shard.SaberCase
