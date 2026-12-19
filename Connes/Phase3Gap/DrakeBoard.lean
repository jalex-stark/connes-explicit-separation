import Connes.Tradeoff.Saber39x40
import Connes.Phase3Gap.BranchBoard

/-! Orient each pair with an old partner for the conditional sign. -/
namespace MIPStar.Connes.Phase3Gap.DrakeBoard
open Tradeoff Weft
set_option maxHeartbeats 5000000

def relocated : List (MyRow 50 39) := [
  ⟨3,⟨1,28⟩,⟨2,4⟩⟩,
  ⟨5,⟨0,17⟩,⟨2,7⟩⟩,
  ⟨6,⟨1,36⟩,⟨2,10⟩⟩,
  ⟨7,⟨0,3⟩,⟨2,24⟩⟩,
  ⟨11,⟨1,29⟩,⟨2,10⟩⟩,
  ⟨14,⟨2,23⟩,⟨1,5⟩⟩,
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

def board := Branch.play plan Saber.table

theorem valid : plan.Valid Saber.table := ⟨by decide +kernel, by decide +kernel⟩

def pairs : List (Fin 29 × Square.J) := [
  (2, 1), (2, 1), (2, 1), (23, 1), (2, 1), (1, 1), (28, 1), (2, 1), (19, 1), (28, 1),
  (22, 1)
]

def partner (i : Fin 11) := pairs.get ⟨i.val,i.isLt⟩

theorem ready : Branch.ready plan Saber.table partner := by decide +kernel

#print axioms ready
#print axioms valid
end MIPStar.Connes.Phase3Gap.DrakeBoard
