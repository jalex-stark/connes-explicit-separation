import Connes.Phase3Small.FlintClosed
import Connes.Phase3Small.Weighted

namespace MIPStar.Connes.Phase3Small.Flint
open Crown
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def basis : Basis frame .seven where
  frame := frame
  roles := rfl
  left _ _ _ := Iff.rfl
  right _ _ _ := Iff.rfl
  centers := centers
  fits := by decide +kernel

theorem weighted_of {r b : ℕ} (f : Weft.Forces FlintPayload.board b)
    (h : ¬ Witness (tiny r)) : Duo.Result small 51 53 (2*r+2*b+75) := by
  have e : Weighted.bits .seven r b = 2*r+2*b+75 := by
    simp only [Weighted.bits,Weighted.budget,Weighted.reserve,Weighted.precision]
    omega
  exact e ▸ Weighted.code (e:=enc) (s:=sheet) (o:=FlintPayload.board)
    (b:=b) (r:=r) basis layout f h wins

theorem weighted : Duo.Result small 51 53 527 :=
  weighted_of (b:=34) (r:=192) FlintPayload.forces Carry.no

#print axioms basis
#print axioms weighted
end MIPStar.Connes.Phase3Small.Flint
