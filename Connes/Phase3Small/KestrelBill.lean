import Connes.Phase3Small.Kestrel
import Connes.Phase3Small.StemVerify

namespace MIPStar.Connes.Phase3Small.Kestrel
open Double (atSlot)

def design : Stem.Design 44 31 31 where
  mast z :=
    if z=0 then ⟨28,29,41,17,11,10,34,5,1,0,atSlot 11,true⟩
    else if z=1 then ⟨29,22,42,3,17,13,29,14,0,1,atSlot 11,false⟩
    else ⟨30,24,43,8,25,26,25,6,0,2,atSlot 34,true⟩
  spare x := if x=41 then some 0 else if x=42 then some 1 else if x=43 then some 2 else none
  repair i := if i=28 then some 0 else if i=29 then some 1 else if i=30 then some 2 else none
  leaf := 7
  path := ⟨28,27,atSlot 34,atSlot 34,atSlot 12,2,true,true,true,false⟩
  job z :=
    if z=0 then ⟨18,atSlot 36,34,34,1,atSlot 33,1,true,false⟩
    else if z=1 then ⟨19,atSlot 5,38,9,1,atSlot 27,1,false,true⟩
    else ⟨24,atSlot 14,24,31,2,atSlot 11,2,false,false⟩
  special y := if y=18 then some 0 else if y=19 then some 1 else if y=24 then some 2 else none

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem checked : Stem.Ready (w:=mask) true centers sheet KestrelPayload.plan Braid.Frame.table
    design oldAgain 1000000 := by
  refine Stem.verify (by decide) (by decide +kernel) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms checked
end MIPStar.Connes.Phase3Small.Kestrel
