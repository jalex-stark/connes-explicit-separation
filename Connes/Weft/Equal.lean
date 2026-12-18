module

public import Connes.Weft.Layout
public import Connes.Braid.FrameTable
public import Connes.Weft.Exact
public import Connes.Weft.Derive
public import Connes.Braid.FramePerfect
public import Connes.Braid.FrameCycles

@[expose] public section
/-! A square deployment with 41 questions on each side, using ten shared rows. -/
namespace MIPStar.Connes.Weft.Equal
open Braid
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sourceRows : List (Fin 51) :=
  [0,1,2,3,5,7,9,10,11,12,13,15,16,18,19,20,23,24,25,26,
    27,28,29,30,31,32,33,34,35,37,38,40,41,42,43,44,46,47,48,49,
    50]

def movedRows : List (MyRow 51 41) :=
  [⟨4,⟨0,26⟩,⟨2,10⟩⟩,⟨6,⟨0,9⟩,⟨1,30⟩⟩,
    ⟨8,⟨0,15⟩,⟨2,28⟩⟩,⟨14,⟨0,18⟩,⟨2,4⟩⟩,
    ⟨17,⟨0,6⟩,⟨2,39⟩⟩,⟨21,⟨0,24⟩,⟨2,5⟩⟩,
    ⟨22,⟨1,11⟩,⟨2,20⟩⟩,⟨36,⟨0,18⟩,⟨2,35⟩⟩,
    ⟨39,⟨1,32⟩,⟨2,3⟩⟩,⟨45,⟨0,8⟩,⟨1,21⟩⟩]

def address : List (Fin 41 ⊕ Fin 10) :=
  [.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inl 4,.inr 1,.inl 5,
    .inr 2,.inl 6,.inl 7,.inl 8,.inl 9,.inl 10,.inr 3,.inl 11,
    .inl 12,.inr 4,.inl 13,.inl 14,.inl 15,.inr 5,.inr 6,.inl 16,
    .inl 17,.inl 18,.inl 19,.inl 20,.inl 21,.inl 22,.inl 23,.inl 24,
    .inl 25,.inl 26,.inl 27,.inl 28,.inr 7,.inl 29,.inl 30,.inr 8,
    .inl 31,.inl 32,.inl 33,.inl 34,.inl 35,.inr 9,.inl 36,.inl 37,
    .inl 38,.inl 39,.inl 40]

def plan : Layout 51 41 10 where
  origin x := sourceRows.get ⟨x.val,x.isLt⟩
  moved i := movedRows.get ⟨i.val,i.isLt⟩
  restore x := address.get ⟨x.val,x.isLt⟩

def board : Play 41 41 := plan.board Braid.Frame.table

theorem valid : plan.Valid Braid.Frame.table := ⟨by decide,by decide⟩

theorem perfect : Perfect board := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  exact play_perfect valid v.base.nontrivial v.base.involution v.base.central
    (Frame.magic v) (Frame.fits v)

theorem forces : Forces board 34 :=
  forces_of_reading valid (b := 28) Frame.canRead (by norm_num)

#print axioms valid
#print axioms perfect
#print axioms forces

end MIPStar.Connes.Weft.Equal
