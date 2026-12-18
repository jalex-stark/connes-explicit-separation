module

public import Connes.TritLabels
public import Connes.FiniteSpec

@[expose] public section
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

/-- Every non-magic row has two filled opposite slots with the correct colors. -/
def covered : Bool :=
  (List.finRange n).all fun x => (c.row x).isSome || paired c x (key c x)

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

def game : CGame := (spec c).game

theorem extend_iff (x : Fin n) (p : K) (y : Fin m) (b : I) (a : J) :
    extend c x p y b a = true ↔ ∃ i, answer (key c x) p i = a ∧ c.check x y i b = true := by
  simp [extend]

theorem clean (x : Fin n) (p : K) (y : Fin m) (b : I) (a : J)
    (e : extend c x p y b a = false) : useful c x p y b = true := by
  rw [useful,Bool.not_eq_true',Bool.eq_false_iff]
  intro h
  have g := List.all_eq_true.mp h a (by simp)
  rw [e] at g
  contradiction

theorem has_original {x : Fin n} {p : K} {y : Fin m} {b : I} {a : J}
    (u : y ∈ c.choices x) (e : extend c x p y b a = false) :
    (mainQ x p,individual y b) ∈ (spec c).pairs := by
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨(x,y),(c.sampled x y).mpr u,?_⟩
  exact List.mem_flatMap.mpr ⟨p,by simp,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨by simp,clean c x p y b a e⟩,rfl⟩⟩

theorem has_selector (y : Fin m) (p : K) :
    (checkQ y p,selector (c.color y)) ∈ (spec c).pairs := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨y,by simp,List.mem_flatMap.mpr ⟨p,by simp,?_⟩⟩
  exact List.mem_cons_self

theorem has_indicator (y : Fin m) (p i : K) :
    (checkQ y p,individual y (box (c.col y) p i)) ∈ (spec c).pairs := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨y,by simp,List.mem_flatMap.mpr ⟨p,by simp,?_⟩⟩
  fin_cases i <;> simp

theorem pos : 0 < (spec c).pairs.length :=
  List.length_pos_of_mem (has_selector c (c.Y 0) 0)

#print axioms has_original
#print axioms has_indicator
#print axioms pos

end MIPStar.Connes.Trit
