import Deprecated.Connes.Phase3Small.HeronBase
import Deprecated.Connes.Phase3Small.TiltBound
import Deprecated.Connes.Phase3Small.IvyCheck
import Deprecated.Connes.Phase3Small.HeronPayload

/-! Declarations formerly in `Connes.Phase3Small.Heron` that no main theorem uses. -/

/-! Placement and encoding data generated from Heron.json by ivy_gen.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Heron
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def readOld : List (Ivy.Seed 31 25) :=
  [.inl (.inl (2,1)),.inl (.inl (0,1)),
    .inl (.inl (0,1)),.inl (.inl (18,1)),
    .inl (.inl (2,1)),.inl (.inl (6,1)),
    .inl (.inl (2,1)),.inl (.inl (19,1)),
    .inl (.inl (7,1)),.inl (.inl (11,1)),
    .inl (.inr ⟨22,1,true,0,1,164238684⟩),.inr (⟨23,21,atSlot 34,atSlot 31,atSlot 43,2⟩,⟨23,0,true,1,1,1295967665⟩),
    .inr (⟨27,26,atSlot 34,atSlot 31,atSlot 43,2⟩,⟨27,0,true,5,1,986576453⟩),.inr (⟨22,28,atSlot 11,atSlot 34,atSlot 43,2⟩,⟨22,0,true,5,1,707941300⟩),
    .inr (⟨26,25,atSlot 31,atSlot 11,atSlot 43,2⟩,⟨26,0,true,9,1,933962247⟩),.inl (.inr ⟨38,2,true,14,1,155332793⟩),
    .inr (⟨23,28,atSlot 34,atSlot 34,atSlot 43,2⟩,⟨23,0,true,13,1,800296482⟩),.inr (⟨8,3,atSlot 1,atSlot 11,atSlot 19,0⟩,⟨8,0,true,28,1,702605419⟩),
    .inl (.inr ⟨27,1,true,6,1,120868055⟩),.inr (⟨29,23,atSlot 31,atSlot 34,atSlot 43,2⟩,⟨29,0,true,5,1,1053721052⟩),
    .inl (.inr ⟨28,1,true,16,1,48918376⟩),.inl (.inr ⟨30,1,true,16,1,32447399⟩),
    .inr (⟨22,25,atSlot 11,atSlot 11,atSlot 43,2⟩,⟨22,0,true,10,1,399804947⟩),.inr (⟨12,6,atSlot 1,atSlot 23,atSlot 2,0⟩,⟨12,0,true,22,1,700616221⟩),
    .inl (.inr ⟨6,2,false,20,1,128271757⟩)]

def old (i : Fin 25) := readOld.getD i.val (.inl (.inl (0,0)))

end MIPStar.Connes.Phase3Small.Heron
