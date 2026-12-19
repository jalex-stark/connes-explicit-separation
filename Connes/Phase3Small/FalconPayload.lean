import Connes.ShardBoard

/-! Payload generated from Falcon.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.FalconPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 51) :=
  [0,1,2,3,5,7,8,9,10,11,15,16,17,18,19,20,
    22,23,24,25,26,29,30,31,32,33,34,36,37,38,40,41,
    42,43,44,46,47,48,49,50]

def relocated : List (MyRow 51 40) :=
  [⟨4,⟨0,25⟩,⟨2,10⟩⟩,⟨6,⟨1,29⟩,⟨0,12⟩⟩,
    ⟨12,⟨0,15⟩,⟨1,33⟩⟩,⟨13,⟨1,30⟩,⟨2,10⟩⟩,
    ⟨14,⟨2,4⟩,⟨0,19⟩⟩,⟨21,⟨0,23⟩,⟨2,10⟩⟩,
    ⟨27,⟨2,16⟩,⟨1,30⟩⟩,⟨28,⟨1,7⟩,⟨0,8⟩⟩,
    ⟨35,⟨2,6⟩,⟨0,27⟩⟩,⟨39,⟨1,31⟩,⟨2,22⟩⟩,
    ⟨45,⟨1,26⟩,⟨0,9⟩⟩,⟨8,⟨2,6⟩,⟨0,7⟩⟩,
    ⟨17,⟨0,12⟩,⟨2,38⟩⟩,⟨22,⟨2,16⟩,⟨1,10⟩⟩,
    ⟨23,⟨2,17⟩,⟨0,10⟩⟩,⟨25,⟨0,19⟩,⟨2,15⟩⟩,
    ⟨29,⟨2,21⟩,⟨1,15⟩⟩,⟨36,⟨0,27⟩,⟨2,7⟩⟩,
    ⟨37,⟨2,28⟩,⟨0,10⟩⟩,⟨44,⟨2,34⟩,⟨0,5⟩⟩]

def address : List (Fin 40 ⊕ Fin 20) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 1,.inl 5,
    .inr 11,.inl 7,.inl 8,.inl 9,.inr 2,.inr 3,.inr 4,.inl 10,
    .inl 11,.inr 12,.inl 13,.inl 14,.inl 15,.inr 5,.inr 13,.inr 14,
    .inl 18,.inr 15,.inl 20,.inr 6,.inr 7,.inr 16,.inl 22,.inl 23,
    .inl 24,.inl 25,.inl 26,.inr 8,.inr 17,.inr 18,.inl 29,.inr 9,
    .inl 30,.inl 31,.inl 32,.inl 33,.inr 19,.inr 10,.inl 35,.inl 36,
    .inl 37,.inl 38,.inl 39]

def plan : Layout 51 40 20 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 40 51 := plan.board Braid.Frame.table

theorem valid : plan.Valid Braid.Frame.table := ⟨by decide +kernel,by decide +kernel⟩

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

#print axioms valid
#print axioms forces
end MIPStar.Connes.Phase3Small.FalconPayload
