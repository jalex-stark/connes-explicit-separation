import Connes.GapFormal.Layout
import Connes.GapFormal.Data

/-! Dinur/paper/squaremeasure.tex. The actual deterministic predicate compares
whole characters. The residual masks are used in the proof only. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeJoin BridgePath
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

variable {H L A B C : Type} {m K n : ℕ} [NeZero K]

/-- Row entries in order. The bottom row uses the coordinate on the label space as its mask. The
fourth row and column do not test the character (sec:square). -/
def leftView (x : Row H L) (y : Col H) (s : Pair m) (v : Bits m) : Bool :=
  match x,y with
  | .inl (.inr _), _ | _, .inl (.inr _) => false
  | _, .inr false => (dot m).bit v s.1
  | _, .inr true => (dot m).bit v s.2
  | _, .inl (.inl _) => (dot m).bit v s.1 ^^ (dot m).bit v s.2

/-- Column entries. The last sign is the quadratic twist on the isotropic label space, using the
same parameterization as the path estimate (sec:square). -/
def rightView (W : Family m K n) (x : Row H (Labels K)) (y : Col H)
    (s : Pair m) (v : Bits m) : Bool :=
  match x,y with
  | .inl (.inr _), _ | _, .inl (.inr _) => false
  | .inl (.inl false), _ => (dot m).bit v s.1
  | .inl (.inl true), _ => (dot m).bit v s.2
  | .inr z, col =>
    let u := W.charts.geometry.left z v
    let w := W.charts.geometry.right z v
    let p := (dot m).bit u s.1 ^^ (dot m).bit w s.2
    match col with
    | .inl _ => (dot m).bit u w ^^ p
    | .inr _ => p

/-- Refine the whole-character equality by an arbitrary second comparison and any extra tests
(sec:square). -/
def refineSquare (W : Family m K n) (l : A → Pair m) (r : B → Pair m)
    (T : Trial (Row H (Labels K)) (Col H) A B C) :
    Trial (Row H (Labels K)) (Col H) A B ((Bits m → Bool) × C) where
  left x y a := (leftView x y (l a), T.left x y a)
  right x y b := (rightView W x y (r b), T.right x y b)
  extra := T.extra

variable [DecidableEq ((Bits m → Bool) × C)] (W : Family m K n) (l : A → Pair m) (r : B → Pair m)
    (T : Trial (Row H (Labels K)) (Col H) A B C)

/-- Split equality of the paired views into the character comparison and the old test
(sec:square). -/
lemma view_test {x y a b} (h : (refineSquare W l r T).bad x y a b = false) :
    leftView x y (l a) = rightView W x y (r b) ∧ T.left x y a = T.right x y b := by
  simpa only [Trial.bad, refineSquare, decide_eq_false_iff_not, ne_eq, not_not,
    Prod.mk.injEq] using h

/-- Both paths can use the refined equality even when it also compares a complete old answer
(sec:square). -/
theorem view_agrees :
    Agrees (W.charts.geometry.sample (gridOf l r))
      ((roles H (Labels K)).tests (refineSquare W l r T).bad) := by
  constructor
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c1) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c2) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c3) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c1) h).1 (W.charts.geometry.w z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c2) h).1 (W.charts.geometry.w z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c3) h).1 (W.charts.geometry.w z)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c1) h).1 (W.charts.geometry.embed z v)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c2) h).1 (W.charts.geometry.embed z v)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c3) h).1 (W.charts.geometry.embed z v)

#print axioms refineSquare
#print axioms view_test
#print axioms view_agrees
end MIPStar.GapFormal.Affine
