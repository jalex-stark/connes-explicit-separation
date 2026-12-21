import Connes.Phase3Small.Original
import Deprecated.Connes.Phase3Small.Coding

/-! Declarations formerly in `Connes.Phase3Small.Original` that no main theorem uses. -/

/-! A full report uses the first two axes on both sides. Thus the same
extraction argument can be applied to the older Double and Shard tables. -/
namespace MIPStar.Connes.Phase3Small.Original
open Square
open Double (Roles Readout Reply Test bitA bitB Slot Reps)
open Duo (Site edge)
variable {w : Roles} {c : Test} {l t d k : ℕ} {T : Rect d k} {δ : ℝ}

theorem linked {u v : Site} (h : edge u v) : (frame w).link u v :=
  ⟨h,fun a i e => congrArg _ ((left w u a i).mp e),fun b j e => congrArg _ ((right w v b j).mp e)⟩

theorem along {u v : Site} (h : Double.path w u v) : (frame w).path u v := by
  obtain ⟨a,b,x,y,q,r,s⟩ := h
  exact ⟨a,b,x,y,linked q,linked r,linked s⟩

def centers (z : Reps w) : (frame w).Centers where
  x := z.x
  y := z.y
  rx := z.rx
  cy := z.cy
  cells _ _ := along (z.first _ _)
  first _ := ⟨along (z.first _ _),along (z.first _ _)⟩
  last _ := ⟨along (z.last _ _),along (z.last _ _)⟩

def delivered (s : Delivered (frame w) c T δ) : Double.Delivered w c T δ where
  p := s.a
  q := s.b
  pos := s.pos
  hit _ _ h := s.hit _ _ (usable h)

#print axioms centers
#print axioms delivered
end MIPStar.Connes.Phase3Small.Original
