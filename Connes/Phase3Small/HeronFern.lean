import Connes.Phase3Small.Heron
import Connes.Phase3Small.FernRead

namespace MIPStar.Connes.Phase3Small.HeronFern
open Heron
def readAgain : List (Fern.Seed 31 25) :=
  [.inl (.inl (2,1)),.inl (.inl (0,1)),
    .inl (.inl (0,1)),.inl (.inl (18,1)),
    .inl (.inl (2,1)),.inl (.inl (6,1)),
    .inl (.inl (2,1)),.inl (.inl (19,1)),
    .inl (.inl (7,1)),.inl (.inl (11,1)),
    .inl (.inr ⟨22,1,true,0,1,164238684⟩),.inr (⟨23,21,Double.atSlot 34,Double.atSlot 31,Double.atSlot 12,2,true,true,true,false⟩,⟨23,0,true,1,1,607947305⟩),
    .inr (⟨27,26,Double.atSlot 34,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨27,0,true,5,1,361871054⟩),.inr (⟨22,28,Double.atSlot 11,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨22,0,true,5,1,361969837⟩),
    .inr (⟨26,25,Double.atSlot 34,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨26,0,true,9,1,368596878⟩),.inl (.inr ⟨38,2,true,14,1,155332793⟩),
    .inr (⟨23,28,Double.atSlot 34,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨23,0,true,13,1,323777229⟩),.inr (⟨8,3,Double.atSlot 1,Double.atSlot 11,Double.atSlot 19,0,true,true,true,false⟩,⟨8,0,true,28,1,359821709⟩),
    .inl (.inr ⟨27,1,true,6,1,120868055⟩),.inr (⟨29,23,Double.atSlot 31,Double.atSlot 34,Double.atSlot 12,2,true,true,true,false⟩,⟨29,0,true,5,1,491946237⟩),
    .inl (.inr ⟨28,1,true,16,1,48918376⟩),.inl (.inr ⟨30,1,true,16,1,32447399⟩),
    .inr (⟨22,25,Double.atSlot 11,Double.atSlot 11,Double.atSlot 12,2,true,true,true,false⟩,⟨22,0,true,10,1,179387901⟩),.inr (⟨12,6,Double.atSlot 23,Double.atSlot 23,Double.atSlot 1,0,true,true,true,false⟩,⟨12,0,true,22,1,305153744⟩),
    .inl (.inr ⟨6,2,false,20,1,128271757⟩)]

def oldAgain (i : Fin 25) := readAgain.getD i.val (.inl (.inl (0,0)))

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Fern.Ready (w:=mask) true centers sheet HeronPayload.plan Braid.Frame.table oldAgain 413000 :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(826000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 46 45 (2*r+b) :=
  Beam.Tilted.via_code (a:=826000) (w:=mask) (s:=sheet) (e:=enc) (o:=HeronPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(413000:ℕ) = 826000 by norm_num] using
      (Fern.restore_axis (Harbor.tilt D) layout checked HeronPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms checked
#print axioms beam_of
end MIPStar.Connes.Phase3Small.HeronFern
