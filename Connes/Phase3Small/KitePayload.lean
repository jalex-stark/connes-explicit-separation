import Connes.ShardBoard

/-! Payload generated from Kite.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.KitePayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 51) :=
  [0,1,2,3,5,7,9,10,11,17,15,16,18,19,20,22,
    23,24,25,26,29,30,31,32,33,34,35,37,38,40,41,42,
    43,44,46,47,48,49,50,36]

def relocated : List (MyRow 51 40) :=
  [⟨4,⟨2,10⟩,⟨0,24⟩⟩,⟨8,⟨2,26⟩,⟨0,6⟩⟩,
    ⟨13,⟨2,10⟩,⟨1,29⟩⟩,⟨14,⟨0,26⟩,⟨2,4⟩⟩,
    ⟨12,⟨0,14⟩,⟨1,32⟩⟩,⟨21,⟨0,22⟩,⟨2,10⟩⟩,
    ⟨27,⟨2,15⟩,⟨1,29⟩⟩,⟨28,⟨0,7⟩,⟨1,6⟩⟩,
    ⟨6,⟨1,28⟩,⟨0,6⟩⟩,⟨45,⟨0,8⟩,⟨1,25⟩⟩,
    ⟨39,⟨1,5⟩,⟨2,3⟩⟩]

def address : List (Fin 40 ⊕ Fin 11) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 8,.inl 5,
    .inr 1,.inl 6,.inl 7,.inl 8,.inr 4,.inr 2,.inr 3,.inl 10,
    .inl 11,.inl 9,.inl 12,.inl 13,.inl 14,.inr 5,.inl 15,.inl 16,
    .inl 17,.inl 18,.inl 19,.inr 6,.inr 7,.inl 20,.inl 21,.inl 22,
    .inl 23,.inl 24,.inl 25,.inl 26,.inl 39,.inl 27,.inl 28,.inr 10,
    .inl 29,.inl 30,.inl 31,.inl 32,.inl 33,.inr 9,.inl 34,.inl 35,
    .inl 36,.inl 37,.inl 38]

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
end MIPStar.Connes.Phase3Small.KitePayload
