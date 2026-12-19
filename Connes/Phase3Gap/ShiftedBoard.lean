import Connes.Tradeoff.Saber39x40

/-! Same moved rows as Saber39x40, with two representatives selected
against the new slot placement. All equalities of slots are rechecked. -/
namespace MIPStar.Connes.Phase3Gap.ShiftedBoard
open Tradeoff Weft
set_option maxHeartbeats 5000000

def relocated : List (MyRow 50 39) := [
  ⟨3,⟨1,28⟩,⟨2,4⟩⟩,
  ⟨5,⟨0,17⟩,⟨2,7⟩⟩,
  ⟨6,⟨1,30⟩,⟨2,10⟩⟩,
  ⟨7,⟨0,3⟩,⟨2,24⟩⟩,
  ⟨11,⟨1,18⟩,⟨2,7⟩⟩,
  ⟨14,⟨1,5⟩,⟨2,23⟩⟩,
  ⟨15,⟨1,9⟩,⟨2,37⟩⟩,
  ⟨16,⟨1,38⟩,⟨2,10⟩⟩,
  ⟨18,⟨0,6⟩,⟨2,16⟩⟩,
  ⟨28,⟨1,4⟩,⟨2,37⟩⟩,
  ⟨43,⟨1,36⟩,⟨2,11⟩⟩
]

def plan : Layout 50 39 11 where
  origin := Saber39x40.plan.origin
  moved i := relocated.get ⟨i.val, i.isLt⟩
  restore := Saber39x40.plan.restore

def board := plan.board Saber.table

theorem valid : plan.Valid Saber.table := ⟨by decide +kernel, by decide +kernel⟩

#print axioms valid
end MIPStar.Connes.Phase3Gap.ShiftedBoard
