import Connes.Phase3Small.Oar
import Connes.ShardBoard

/-! Payload generated from Sloop.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.SloopPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 51) :=
  [0,1,2,3,5,7,9,10,11,15,16,17,18,19,20,23,
    24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,
    41,42,43,44,46,47,48,49,50,38,31,31]

def relocated : List (MyRow 51 44) :=
  [⟨4,⟨0,24⟩,⟨2,12⟩⟩,⟨6,⟨1,29⟩,⟨0,6⟩⟩,
    ⟨8,⟨2,26⟩,⟨0,6⟩⟩,⟨12,⟨1,34⟩,⟨0,14⟩⟩,
    ⟨13,⟨1,31⟩,⟨2,12⟩⟩,⟨14,⟨2,4⟩,⟨0,17⟩⟩,
    ⟨21,⟨0,22⟩,⟨2,12⟩⟩,⟨22,⟨1,9⟩,⟨2,19⟩⟩,
    ⟨28,⟨1,6⟩,⟨0,7⟩⟩,⟨45,⟨1,25⟩,⟨0,8⟩⟩,
    ⟨17,⟨2,11⟩,⟨0,6⟩⟩,⟨19,⟨2,13⟩,⟨1,3⟩⟩,
    ⟨23,⟨2,15⟩,⟨0,9⟩⟩,⟨24,⟨2,16⟩,⟨0,9⟩⟩,
    ⟨25,⟨0,17⟩,⟨2,14⟩⟩,⟨27,⟨2,19⟩,⟨1,31⟩⟩,
    ⟨29,⟨2,20⟩,⟨1,14⟩⟩,⟨30,⟨0,21⟩,⟨2,3⟩⟩,
    ⟨35,⟨2,26⟩,⟨0,17⟩⟩,⟨37,⟨2,28⟩,⟨0,9⟩⟩,
    ⟨25,⟨0,17⟩,⟨2,14⟩⟩,⟨25,⟨0,17⟩,⟨2,14⟩⟩,
    ⟨48,⟨2,38⟩,⟨0,5⟩⟩,⟨49,⟨0,39⟩,⟨2,11⟩⟩,
    ⟨50,⟨0,40⟩,⟨1,12⟩⟩,⟨25,⟨0,17⟩,⟨2,14⟩⟩,
    ⟨42,⟨1,33⟩,⟨2,31⟩⟩,⟨25,⟨0,17⟩,⟨2,14⟩⟩,
    ⟨38,⟨1,29⟩,⟨0,41⟩⟩,⟨31,⟨0,22⟩,⟨1,42⟩⟩,
    ⟨31,⟨0,22⟩,⟨1,43⟩⟩,
    ⟨25,⟨0,17⟩,⟨2,14⟩⟩,⟨44,⟨0,35⟩,⟨2,6⟩⟩]

def address : List (Fin 44 ⊕ Fin 33) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 1,.inl 5,
    .inr 2,.inl 6,.inl 7,.inl 8,.inr 3,.inr 4,.inr 5,.inl 9,
    .inl 10,.inr 10,.inl 12,.inr 11,.inl 14,.inr 6,.inr 7,.inr 12,
    .inr 13,.inr 31,.inl 18,.inr 15,.inr 8,.inr 16,.inr 17,.inr 29,
    .inl 23,.inl 24,.inl 25,.inr 18,.inl 27,.inr 19,.inr 28,.inl 30,
    .inl 31,.inl 32,.inr 26,.inl 34,.inr 32,.inr 9,.inl 36,.inl 37,
    .inr 22,.inr 23,.inr 24]

def plan : Layout 51 44 33 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 44 64 := plan.board Braid.Frame.table

theorem valid : plan.Valid Braid.Frame.table := ⟨by decide +kernel,by decide +kernel⟩

theorem clipped : plan.Valid (Crew.page Oar.first) := ⟨by decide +kernel,by decide +kernel⟩

#print axioms valid
#print axioms clipped
end MIPStar.Connes.Phase3Small.SloopPayload
