import Connes.TritLabels
import Connes.FiniteSpec

/-! TRIT §1. A three-answer versus two-answer verifier. The indicator
questions for Bob are shared by every Alice question. Three further
questions suffice to calibrate the physical sides of all boxes. -/
namespace MIPStar.Connes.Trit

open Square Win
variable {n m : ℕ} (c : Board n m)

def paired (x : Fin n) (j : J) : Bool :=
  [0,1].all fun p => match c.slot x j p with
    | none => false
    | some (y,_) => c.color y == j

def key (x : Fin n) : J :=
  if (c.row x).isSome || paired c x 0 then 0 else if paired c x 1 then 1 else 2

/-- If the indicator says yes, the compressed answer must have a valid extension. -/
def extend (x : Fin n) (p : K) (y : Fin m) (b : I) (a : J) : Bool :=
  (List.finRange 4).any fun i => (answer (key c x) p i == a) && c.check x y i b

/-- On a box query ask whether the branch is active, or read one of its outcomes. -/
def test : A n m → B m → J → K → Bool
  | (.inl x,p), .inl (y,b), a, r => (r != 0) || extend c x p y b a
  | (.inl _,_), .inr _, _, _ => true
  | (.inr y,p), .inl (z,b), a, r =>
    if z = y ∧ side (c.col y) b = p then decide ((r = 0) ↔ (a = shade (c.col y) p b))
    else true
  | (.inr y,p), .inr j, a, r =>
    if j = c.color y then decide ((r = p) ↔ (a ≠ 2)) else true

def useful (x : Fin n) (p : K) (y : Fin m) (b : I) : Bool :=
  !((List.finRange 3).all (extend c x p y b))

def original : List (A n m × B m) :=
  c.samples.flatMap fun xy => (List.finRange 2).flatMap fun p =>
    ((List.finRange 4).filter (useful c xy.1 p xy.2)).map fun b =>
      (mainQ xy.1 p,individual xy.2 b)

def calibration : List (A n m × B m) :=
  (List.finRange m).flatMap fun y => (List.finRange 2).flatMap fun p =>
    let a := checkQ (n := n) y p
    [(a,selector (c.color y)),(a,individual y (box (c.col y) p 0)),
      (a,individual y (box (c.col y) p 1))]

def spec : FiniteSpec ((n+m)*2) (m*4+3) 3 2 (A n m) (B m) :=
  ⟨idxA,idxB,original c ++ calibration c,test c⟩

end MIPStar.Connes.Trit
