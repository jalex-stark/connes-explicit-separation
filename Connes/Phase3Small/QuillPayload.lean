import Connes.ShardBoard

/-! Payload generated from Quill.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.QuillPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 51) :=
  [0,1,2,3,5,39,7,9,10,11,12,15,16,18,19,20,
    27,23,24,25,26,29,30,31,32,33,34,35,37,38,40,41,
    42,43,44,46,47,48,49,50]

def relocated : List (MyRow 51 40) :=
  [⟨4,⟨0,25⟩,⟨2,13⟩⟩,⟨6,⟨0,7⟩,⟨1,29⟩⟩,
    ⟨13,⟨1,16⟩,⟨2,13⟩⟩,⟨14,⟨0,27⟩,⟨2,11⟩⟩,
    ⟨17,⟨0,7⟩,⟨2,38⟩⟩,⟨21,⟨0,23⟩,⟨2,13⟩⟩,
    ⟨22,⟨1,11⟩,⟨2,16⟩⟩,⟨28,⟨0,8⟩,⟨1,7⟩⟩,
    ⟨36,⟨0,27⟩,⟨2,34⟩⟩,⟨8,⟨0,10⟩,⟨2,27⟩⟩,
    ⟨45,⟨0,9⟩,⟨1,26⟩⟩]

def address : List (Fin 40 ⊕ Fin 11) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 1,.inl 6,
    .inr 9,.inl 7,.inl 8,.inl 9,.inl 10,.inr 2,.inr 3,.inl 11,
    .inl 12,.inr 4,.inl 13,.inl 14,.inl 15,.inr 5,.inr 6,.inl 17,
    .inl 18,.inl 19,.inl 20,.inl 16,.inr 7,.inl 21,.inl 22,.inl 23,
    .inl 24,.inl 25,.inl 26,.inl 27,.inr 8,.inl 28,.inl 29,.inl 5,
    .inl 30,.inl 31,.inl 32,.inl 33,.inl 34,.inr 10,.inl 35,.inl 36,
    .inl 37,.inl 38,.inl 39]

def plan : Layout 51 40 11 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 40 42 := plan.board Braid.Frame.table

theorem valid : plan.Valid Braid.Frame.table := ⟨by decide,by decide⟩

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Braid.Frame.canRead (by norm_num)

#print axioms valid
#print axioms forces
end MIPStar.Connes.Phase3Small.QuillPayload
