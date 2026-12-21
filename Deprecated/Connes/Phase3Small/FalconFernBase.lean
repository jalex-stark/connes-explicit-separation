import Deprecated.Connes.Phase3Small.FalconBase
import Deprecated.Connes.Phase3Small.FernRead

namespace MIPStar.Connes.Phase3Small.FalconFern
open Falcon
def readAgain : List (Fern.Seed 31 20) :=
  [.inl (.inl (2,1)),.inl (.inl (0,1)),
    .inl (.inl (18,1)),.inl (.inl (2,1)),
    .inl (.inl (6,1)),.inl (.inl (2,1)),
    .inl (.inl (14,1)),.inl (.inl (7,1)),
    .inl (.inl (6,1)),.inl (.inl (28,1)),
    .inl (.inl (11,1)),.inl (.inr ⟨27,1,true,0,1,130210424⟩),
    .inl (.inr ⟨0,1,true,22,1,162442750⟩),.inl (.inr ⟨37,2,true,19,1,173238468⟩),
    .inr (⟨27,26,Double.atSlot 34,Double.atSlot 34,Double.atSlot 2,2,true,true,true,false⟩,⟨27,0,true,5,1,361871054⟩),.inl (.inr ⟨6,1,true,21,1,70068915⟩),
    .inr (⟨23,28,Double.atSlot 34,Double.atSlot 34,Double.atSlot 2,2,true,true,true,false⟩,⟨23,0,true,13,1,278484289⟩),.inl (.inr ⟨6,1,true,26,1,167705120⟩),
    .inr (⟨29,23,Double.atSlot 31,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨29,0,true,5,1,491946237⟩),.inl (.inr ⟨26,1,true,10,1,79088478⟩)]

def oldAgain (i : Fin 20) := readAgain.getD i.val (.inl (.inl (0,0)))

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Fern.Ready (w:=mask) false centers sheet FalconPayload.plan Braid.Frame.table oldAgain 324000 :=
  by decide +kernel

end MIPStar.Connes.Phase3Small.FalconFern
