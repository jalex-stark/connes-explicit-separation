import Connes.SaberBoard

/-! Payload generated from Pearl.json. The moved rows and the two selected
representatives are checked against the uncompressed board. -/
namespace MIPStar.Connes.Phase3Small.PearlPayload
open Weft
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def original : List (Fin 50) :=
  [0,1,2,4,8,9,10,12,13,17,20,21,22,23,24,25,
    26,27,29,30,31,32,33,7,35,36,37,38,39,40,41,42,
    44,45,46,47,48,49]

def relocated : List (MyRow 50 38) :=
  [⟨3,⟨1,27⟩,⟨2,7⟩⟩,⟨5,⟨0,16⟩,⟨2,4⟩⟩,
    ⟨6,⟨1,35⟩,⟨2,4⟩⟩,⟨34,⟨0,15⟩,⟨2,23⟩⟩,
    ⟨11,⟨1,28⟩,⟨2,8⟩⟩,⟨14,⟨1,9⟩,⟨2,22⟩⟩,
    ⟨16,⟨1,37⟩,⟨2,4⟩⟩,⟨18,⟨0,23⟩,⟨2,15⟩⟩,
    ⟨28,⟨1,10⟩,⟨2,36⟩⟩,⟨43,⟨1,35⟩,⟨2,24⟩⟩,
    ⟨15,⟨1,9⟩,⟨2,36⟩⟩,⟨19,⟨1,20⟩,⟨2,4⟩⟩]

def address : List (Fin 38 ⊕ Fin 12) :=
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 3,.inr 1,.inr 2,.inl 23,
    .inl 4,.inl 5,.inl 6,.inr 4,.inl 7,.inl 8,.inr 5,.inr 10,
    .inr 6,.inl 9,.inr 7,.inr 11,.inl 10,.inl 11,.inl 12,.inl 13,
    .inl 14,.inl 15,.inl 16,.inl 17,.inr 8,.inl 18,.inl 19,.inl 20,
    .inl 21,.inl 22,.inr 3,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,
    .inl 29,.inl 30,.inl 31,.inr 9,.inl 32,.inl 33,.inl 34,.inl 35,
    .inl 36,.inl 37]

def plan : Layout 50 38 12 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 38 41 := plan.board Saber.table

theorem valid : plan.Valid Saber.table := ⟨by decide,by decide⟩

theorem forces : Forces board 59 :=
  Saber.forces_of_reading valid (b := 53) Saber.canRead (by norm_num)

#print axioms valid
#print axioms forces
end MIPStar.Connes.Phase3Small.PearlPayload
