module

public import Connes.Weft.Exact
public import Connes.SaberSeal

@[expose] public section
/-! Eleven relocated two-axis rows of `Saber.table` (50 × 29 → 39 × 40).
Enables exact 10 × 10 single-square routing (`Single10`). -/
namespace MIPStar.Connes.Tradeoff.Saber39x40
open Weft
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def original : List (Fin 50) :=
  [
    0,1,2,4,8,9,10,12,13,17,19,20,21,
    22,23,24,25,26,27,29,30,31,32,33,34,35,
    36,37,38,39,40,41,42,44,45,46,47,48,49
  ]

def relocated : List (MyRow 50 39) :=
  [
    ⟨3,⟨1,28⟩,⟨2,4⟩⟩,⟨5,⟨0,17⟩,⟨2,7⟩⟩,⟨6,⟨1,30⟩,⟨2,8⟩⟩,
    ⟨7,⟨0,3⟩,⟨2,24⟩⟩,⟨11,⟨1,18⟩,⟨2,10⟩⟩,⟨14,⟨1,5⟩,⟨2,23⟩⟩,
    ⟨15,⟨1,9⟩,⟨2,37⟩⟩,⟨16,⟨1,38⟩,⟨2,4⟩⟩,⟨18,⟨0,6⟩,⟨2,16⟩⟩,
    ⟨28,⟨1,11⟩,⟨2,37⟩⟩,⟨43,⟨1,36⟩,⟨2,25⟩⟩
  ]

def address : List (Fin 39 ⊕ Fin 11) :=
  [
    .inl 0,.inl 1,.inl 2,.inr 0,.inl 3,.inr 1,.inr 2,.inr 3,.inl 4,.inl 5,
    .inl 6,.inr 4,.inl 7,.inl 8,.inr 5,.inr 6,.inr 7,.inl 9,.inr 8,.inl 10,
    .inl 11,.inl 12,.inl 13,.inl 14,.inl 15,.inl 16,.inl 17,.inl 18,.inr 9,.inl 19,
    .inl 20,.inl 21,.inl 22,.inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,
    .inl 30,.inl 31,.inl 32,.inr 10,.inl 33,.inl 34,.inl 35,.inl 36,.inl 37,.inl 38
  ]

def plan : Layout 50 39 11 where
  origin x := original.get ⟨x.val, x.isLt⟩
  moved i := relocated.get ⟨i.val, i.isLt⟩
  restore x := address.get ⟨x.val, x.isLt⟩

def board : Play 39 40 := plan.board Saber.table

theorem valid : plan.Valid Saber.table := ⟨by decide, by decide⟩

theorem forces : Forces board 59 :=
  Saber.forces_of_reading valid (b := 53) Saber.canRead (by norm_num)

#print axioms valid
#print axioms forces
end MIPStar.Connes.Tradeoff.Saber39x40
