import Connes.Phase3Small.Skiff
import Connes.Phase3Small.CanopyVerify

namespace MIPStar.Connes.Phase3Small.Skiff
open Double (atSlot)

def design : Canopy.Design 44 31 33 where
  mast z :=
    if z=0 then ⟨28,29,41,17,11,10,8,5,1,0,atSlot 11,true⟩
    else if z=1 then ⟨29,22,42,3,17,13,29,14,0,1,atSlot 11,false⟩
    else ⟨30,22,43,3,17,13,29,14,0,1,atSlot 11,false⟩
  spare x := if x=41 then some 0 else if x=42 then some 1 else if x=43 then some 2 else none
  repair i := if i=28 then some 0 else if i=29 then some 1 else if i=30 then some 2 else none
  leaf := 7
  path := ⟨28,27,atSlot 34,atSlot 34,atSlot 12,2,true,true,true,false⟩
  job z :=
    if z=0 then ⟨18,atSlot 36,34,34,1,atSlot 33,1,true,false⟩
    else if z=1 then ⟨19,atSlot 5,38,9,1,atSlot 27,1,false,true⟩
    else if z=2 then ⟨24,atSlot 14,24,31,2,atSlot 11,2,false,false⟩
    else ⟨22,atSlot 41,41,11,2,atSlot 11,2,true,true⟩
  invert y := if y=5 then ⟨5,10,0,0,atSlot 23,9,0,true⟩
    else ⟨14,17,0,1,atSlot 27,31,1,false⟩
  inverted y := y==5 || y==14
  choose i y := if (i=10 ∨ i=23) ∧ y=22 then some 41 else none
  special y := if y=18 then some 0 else if y=19 then some 1 else if y=24 then some 2 else
    if y=22 then some 3 else none

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem checked : Canopy.Ready (w:=mask) true centers sheet SkiffPayload.plan (Crew.page Deck.first)
    design oldAgain 584000 := by
  refine Canopy.verify (by decide) (by decide +kernel) ?_ ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms checked
end MIPStar.Connes.Phase3Small.Skiff
