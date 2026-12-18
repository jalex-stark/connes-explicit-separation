module

public import Connes.Weft.Exact
public import Connes.SaberSeal

@[expose] public section
/-! SPOOL §2. Generated from Spool/routes/saber40b.json by Spool/board.py. -/
namespace MIPStar.Connes.Saber.Balance
open Weft
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def original : List (Fin 50) :=
  [0,1,2,4,8,9,10,12,13,15,17,19,20,21,22,23,24,25,26,27,
    29,30,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,49]

def relocated : List (MyRow 50 40) :=
  [⟨3,⟨1,29⟩,⟨2,11⟩⟩,⟨5,⟨0,18⟩,⟨2,4⟩⟩,
    ⟨6,⟨1,31⟩,⟨2,7⟩⟩,⟨7,⟨0,3⟩,⟨2,25⟩⟩,
    ⟨11,⟨1,19⟩,⟨2,8⟩⟩,⟨14,⟨1,5⟩,⟨2,24⟩⟩,
    ⟨16,⟨1,39⟩,⟨2,11⟩⟩,⟨18,⟨0,6⟩,⟨2,17⟩⟩,
    ⟨28,⟨1,34⟩,⟨2,9⟩⟩,⟨43,⟨1,37⟩,⟨2,26⟩⟩]

def address : List (Fin 40 ⊕ Fin 10) :=
  [.inl 0,.inl 1,.inl 2,.inr 0,.inl 3,.inr 1,.inr 2,.inr 3,
    .inl 4,.inl 5,.inl 6,.inr 4,.inl 7,.inl 8,.inr 5,.inl 9,
    .inr 6,.inl 10,.inr 7,.inl 11,.inl 12,.inl 13,.inl 14,.inl 15,
    .inl 16,.inl 17,.inl 18,.inl 19,.inr 8,.inl 20,.inl 21,.inl 22,
    .inl 23,.inl 24,.inl 25,.inl 26,.inl 27,.inl 28,.inl 29,.inl 30,
    .inl 31,.inl 32,.inl 33,.inr 9,.inl 34,.inl 35,.inl 36,.inl 37,
    .inl 38,.inl 39]

def plan : Layout 50 40 10 where
  origin x := original.get ⟨x.val,x.isLt⟩
  moved i := relocated.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 40 39 := plan.board Saber.table

theorem valid : plan.Valid Saber.table := ⟨by decide,by decide⟩

theorem forces : Forces board 59 :=
  Saber.forces_of_reading valid (b := 53) Saber.canRead (by norm_num)

#print axioms valid
#print axioms forces

theorem perfect : Perfect board := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  exact play_perfect valid v.base.nontrivial v.base.involution v.base.central
    (Saber.magic v) (Saber.fits v)

#print axioms perfect
end MIPStar.Connes.Saber.Balance
