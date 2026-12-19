import Connes.ShardBoard

/-! Payload generated from Auk.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.AukPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 51) :=
  [0,1,2,3,5,7,9,10,11,15,16,18,19,20,22,23,
    24,25,26,29,30,31,32,33,34,35,37,38,40,41,42,43,
    44,46,47,48,49,50,41]

def relocated : List (MyRow 51 39) :=
  [⟨4,⟨0,23⟩,⟨2,9⟩⟩,⟨6,⟨1,27⟩,⟨0,6⟩⟩,
    ⟨8,⟨2,25⟩,⟨0,6⟩⟩,⟨12,⟨0,13⟩,⟨1,31⟩⟩,
    ⟨13,⟨1,28⟩,⟨2,4⟩⟩,⟨14,⟨0,25⟩,⟨2,4⟩⟩,
    ⟨17,⟨2,36⟩,⟨0,6⟩⟩,⟨21,⟨0,21⟩,⟨2,9⟩⟩,
    ⟨27,⟨2,14⟩,⟨1,28⟩⟩,⟨28,⟨1,6⟩,⟨0,7⟩⟩,
    ⟨36,⟨0,25⟩,⟨2,32⟩⟩,⟨39,⟨1,38⟩,⟨2,20⟩⟩,
    ⟨45,⟨1,24⟩,⟨0,8⟩⟩,⟨22,⟨2,14⟩,⟨1,9⟩⟩,
    ⟨41,⟨2,29⟩,⟨1,38⟩⟩,⟨44,⟨2,32⟩,⟨0,5⟩⟩,
    ⟨50,⟨0,37⟩,⟨1,11⟩⟩]

def address : List (Fin 39 ⊕ Fin 17) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 1,.inl 5,
    .inr 2,.inl 6,.inl 7,.inl 8,.inr 3,.inr 4,.inr 5,.inl 9,
    .inl 10,.inr 6,.inl 11,.inl 12,.inl 13,.inr 7,.inr 13,.inl 15,
    .inl 16,.inl 17,.inl 18,.inr 8,.inr 9,.inl 19,.inl 20,.inl 21,
    .inl 22,.inl 23,.inl 24,.inl 25,.inr 10,.inl 26,.inl 27,.inr 11,
    .inl 28,.inr 14,.inl 30,.inl 31,.inr 15,.inr 12,.inl 33,.inl 34,
    .inl 35,.inl 36,.inr 16]

def plan : Layout 51 39 17 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 39 48 := plan.board Braid.Frame.table

theorem valid : plan.Valid Braid.Frame.table := ⟨by decide +kernel,by decide +kernel⟩

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

#print axioms valid
#print axioms forces
end MIPStar.Connes.Phase3Small.AukPayload
