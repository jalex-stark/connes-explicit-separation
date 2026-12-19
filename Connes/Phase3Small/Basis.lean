import Connes.Phase3Small.Schedule

/-! Changing the two local tests of a complete answer can reduce the
number of indirect comparisons. The equivalence relations on reports
are checked explicitly, so this leaves the game exactly unchanged. -/
namespace MIPStar.Connes.Phase3Small
open Square
open Double (Readout Test)
open Shard (Sheet)

structure Basis (w : Frame) (τ : Tier) where
  frame : Frame
  roles : frame.w = w.w
  left : ∀ u i j, frame.left u i = frame.left u j ↔ w.left u i = w.left u j
  right : ∀ v i j, frame.right v i = frame.right v j ↔ w.right v i = w.right v j
  centers : frame.Centers
  fits : Fits centers τ

namespace Basis
variable {w : Frame} {τ : Tier} {n m l t : ℕ} {s : Sheet n m} {o : Weft.Play n m}

def defaultBasis (z : w.Centers) : Basis w .general where
  frame := w
  roles := rfl
  left _ _ _ := Iff.rfl
  right _ _ _ := Iff.rfl
  centers := z
  fits := always z

variable (q : Basis w τ)

theorem valid (a : Valid s w o) : Valid s q.frame o where
  first := a.first
  last := a.last
  all x y h := by
    have r := a.all x y h
    simpa only [covers,Frame.usable,Frame.cross,q.left,q.right,q.roles] using r

theorem played (c : Test) (x : Readout l) (y : Readout t) :
    q.frame.played c x y = w.played c x y := by
  have h : q.frame.check c = w.check c := by
    funext i j a b
    simp only [Frame.check,Frame.test,Frame.cross,q.left,q.right,q.roles]
  unfold Frame.played
  rw [h]

#print axioms valid
#print axioms played
end Basis
end MIPStar.Connes.Phase3Small
