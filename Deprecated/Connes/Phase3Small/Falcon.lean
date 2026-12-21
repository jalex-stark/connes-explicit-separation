import Deprecated.Connes.Phase3Small.FalconBase
import Deprecated.Connes.Phase3Small.SpurBound
import Deprecated.Connes.Phase3Small.IvyCheck
import Deprecated.Connes.Phase3Small.FalconPayload

/-! Declarations formerly in `Connes.Phase3Small.Falcon` that no main theorem uses. -/

/-! Placement and encoding data generated from Falcon.json by ivy_gen.py.
All links are checked against the actual Lean board. -/
namespace MIPStar.Connes.Phase3Small.Falcon
open Square
open Duo (Site site number)
open Double (Roles Reply atSlot code Plan)
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def readOld : List (Ivy.Seed 31 20) :=
  [.inl (.inl (2,1)),.inl (.inl (0,1)),
    .inl (.inl (18,1)),.inl (.inl (2,1)),
    .inl (.inl (6,1)),.inl (.inl (2,1)),
    .inl (.inl (14,1)),.inl (.inl (7,1)),
    .inl (.inl (6,1)),.inl (.inl (28,1)),
    .inl (.inl (11,1)),.inl (.inr ⟨27,1,true,0,1,130210424⟩),
    .inl (.inr ⟨0,1,true,22,1,162442750⟩),.inl (.inr ⟨37,2,true,19,1,173238468⟩),
    .inr (⟨27,26,atSlot 34,atSlot 31,atSlot 43,2⟩,⟨27,0,true,5,1,986576453⟩),.inl (.inr ⟨6,1,true,21,1,70068915⟩),
    .inr (⟨23,28,atSlot 34,atSlot 34,atSlot 43,2⟩,⟨23,0,true,13,1,760252066⟩),.inl (.inr ⟨6,1,true,26,1,167705120⟩),
    .inr (⟨29,23,atSlot 31,atSlot 34,atSlot 43,2⟩,⟨29,0,true,5,1,1053721052⟩),.inl (.inr ⟨26,1,true,10,1,79088478⟩)]

def old (i : Fin 20) := readOld.getD i.val (.inl (.inl (0,0)))

end MIPStar.Connes.Phase3Small.Falcon
