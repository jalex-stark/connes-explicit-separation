import Connes.SaberBorrow
import Deprecated.Connes.SaberTiles
import Deprecated.Connes.BlockBias.Read
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.DuoData
import Deprecated.Connes.WideStripe
import Deprecated.Connes.Sail.Pulse

/-! Declarations formerly in `Connes.SaberBorrow` that no main theorem uses. -/

/-! SPOOL §3. No extra mirror questions. Each single-bit copy
has an ordinary comparison in common with the full report. -/
namespace MIPStar.Connes.Shard.SaberCase
open Square
open Duo (Site site number)
open Double (Roles Reps stepTest path_of atSlot code Plan)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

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

end MIPStar.Connes.Shard.SaberCase
